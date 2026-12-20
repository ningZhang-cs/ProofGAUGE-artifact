from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path

from proofgauge_rocq.core.json_io import write_json
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor
from proofgauge_rocq.runners.rocq_runner import require_coqc


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUTPUT = ROOT / "datasets" / "maintainability-rq" / "coqstoq-3proj-agent-s2"
DEFAULT_PROJECTS = (
    "coq-contribs-zfc",
    "coq-community-bertrand",
    "coq-community-huffman",
)
THEOREM_HEAD_RE = re.compile(
    r"^\s*(?:Theorem|Lemma|Corollary|Proposition|Fact|Example)\s+(?P<name>\w+)\b"
)
ADMITTED_PROOF = """Proof.
Admitted."""


@dataclass(frozen=True)
class ProjectSpec:
    repo: str
    logical_name: str
    rocq_root_flag: str
    rocq_root: Path
    source_root: Path

    @property
    def source_dir(self) -> Path:
        return self.source_root / self.repo

    @property
    def workspace_load_path(self) -> Path:
        return Path(self.repo) / self.rocq_root


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Prepare theorem-level agent tasks from multiple CoqStoq projects."
    )
    parser.add_argument("--output", default=DEFAULT_OUTPUT, type=Path)
    parser.add_argument(
        "--source-root", required=True, type=Path,
        help="Directory containing the CoqStoq unity-test-repos projects.",
    )
    project_options = parser.add_mutually_exclusive_group()
    project_options.add_argument(
        "--projects",
        nargs="+",
        default=list(DEFAULT_PROJECTS),
        help="CoqStoq unity-test-repos project directories.",
    )
    project_options.add_argument(
        "--paper-projects", action="store_true",
        help="Use the 13 repositories listed in the frozen Rocq source manifest.",
    )
    parser.add_argument(
        "--limit-per-project",
        default=0,
        type=int,
        help="0 means no per-project task limit.",
    )
    parser.add_argument("--timeout-seconds", default=300, type=int)
    parser.add_argument(
        "--validate-tasks",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Compile each admitted task and keep only tasks that are well-formed.",
    )
    parser.add_argument(
        "--agent-type",
        default="codex",
        choices=["codex", "codex_cli", "claude", "claude_code", "opencode"],
    )
    parser.add_argument("--model", default=None)
    parser.add_argument("--reasoning-effort", choices=["low", "medium", "high", "xhigh"], default="high")
    parser.add_argument(
        "--repair-strategy",
        default=None,
        help="Defaults to the selected agent backend.",
    )
    args = parser.parse_args()

    if args.limit_per_project < 0 or args.timeout_seconds < 1:
        parser.error("--limit-per-project must be non-negative; --timeout-seconds must be positive.")
    source_root = args.source_root.resolve()
    paper_files = {}
    if args.paper_projects:
        manifest = ROOT.parents[1] / "data/frozen/rocq/source_manifest.json"
        projects = json.loads(manifest.read_text())["projects"]
        specs = [
            ProjectSpec(item["repo"], item["logical_name"], item["rocq_root_flag"],
                        Path(item["rocq_root"]), source_root)
            for item in projects
        ]
        paper_files = {item["repo"]: [Path(p) for p in item["project_files"]] for item in projects}
        if args.output == DEFAULT_OUTPUT:
            args.output = ROOT.parents[1] / "runs/rocq-input"
    try:
        if not args.paper_projects:
            specs = [_project_spec(name, source_root=source_root) for name in args.projects]
        if args.validate_tasks:
            require_coqc()
    except (OSError, RuntimeError) as exc:
        parser.error(str(exc))
    output_dir = args.output.resolve()
    workspace = output_dir / "workspace"
    workspace.mkdir(parents=True, exist_ok=True)

    all_tasks: list[dict[str, object]] = []
    manifest_projects = []
    coqc_args: list[str] = []
    for spec in specs:
        if not spec.source_dir.is_dir():
            raise FileNotFoundError(f"Missing CoqStoq project: {spec.source_dir}")
        project_workspace = workspace / spec.repo
        project_files = paper_files[spec.repo] if args.paper_projects else _project_files(spec)
        _copy_project_files(spec, project_files, project_workspace)
        dependencies = _dependency_closure(spec, project_files)
        tasks = _extract_tasks(
            spec=spec,
            project_files=project_files,
            project_workspace=project_workspace,
            base_dir=output_dir,
            dependencies=dependencies,
            limit=args.limit_per_project,
        )
        if args.validate_tasks:
            tasks = _filter_compilable_tasks(
                tasks=tasks,
                workspace=workspace,
                coqc_args=[*coqc_args, spec.rocq_root_flag, str(spec.workspace_load_path), spec.logical_name],
                timeout_seconds=60,
            )
        all_tasks.extend(tasks)
        coqc_args.extend([spec.rocq_root_flag, str(spec.workspace_load_path), spec.logical_name])
        manifest_projects.append(
            {
                "repo": spec.repo,
                "logical_name": spec.logical_name,
                "rocq_root_flag": spec.rocq_root_flag,
                "rocq_root": str(spec.rocq_root),
                "workspace_load_path": str(spec.workspace_load_path),
                "project_files": [str(path) for path in project_files],
                "task_count": len(tasks),
            }
        )

    if not all_tasks:
        parser.error("No usable tasks prepared. Check the project sources and Coq dependencies.")
    repair_strategy = args.repair_strategy or {
        "codex": "codex_cli", "claude": "claude_code",
    }.get(args.agent_type, args.agent_type)
    config = {
        "dataset_id": output_dir.name,
        "repair_strategy": repair_strategy,
        "agent": {
            "type": args.agent_type,
            "sandbox": "workspace-write",
            "approval": "acceptEdits" if args.agent_type in {"claude", "claude_code"} else "never",
            "timeout_seconds": args.timeout_seconds,
            **({"reasoning_effort": args.reasoning_effort} if args.agent_type in {"codex", "codex_cli"} else {}),
            **({"model": args.model} if args.model else {}),
        },
        "project": {
            "root": "workspace",
            "coqc_args": coqc_args,
            "compile_before": [],
            "timeout_seconds": 60,
        },
        "agent_tasks": all_tasks,
        "variants": [],
        "events": [],
    }
    config_path = output_dir / "pipeline_config.json"
    write_json(config_path, config)
    write_json(
        output_dir / "manifest.json",
        {
            "source_root": str(source_root),
            "projects": manifest_projects,
            "task_count": len(all_tasks),
            "config": str(config_path),
        },
    )
    print(
        json.dumps(
            {
                "dataset": str(output_dir),
                "config": str(config_path),
                "projects": len(specs),
                "task_count": len(all_tasks),
                "timeout_seconds": args.timeout_seconds,
            **({"reasoning_effort": args.reasoning_effort} if args.agent_type in {"codex", "codex_cli"} else {}),
            },
            indent=2,
        )
    )


def _project_spec(repo: str, *, source_root: Path) -> ProjectSpec:
    source_dir = source_root / repo
    rocq_project = _find_coq_project_file(source_dir)
    if rocq_project is None:
        raise FileNotFoundError(f"Missing _CoqProject for {repo}")
    tokens = rocq_project.read_text().split()
    for index, token in enumerate(tokens[:-2]):
        if token in {"-R", "-Q"}:
            root = tokens[index + 1]
            logical = tokens[index + 2]
            return ProjectSpec(
                repo=repo,
                logical_name=logical,
                rocq_root_flag=token,
                rocq_root=Path(root),
                source_root=source_root,
            )
    return ProjectSpec(
        repo=repo,
        logical_name=_safe_logical_name(repo),
        rocq_root_flag="-R",
        rocq_root=Path("."),
        source_root=source_root,
    )


def _find_coq_project_file(source_dir: Path) -> Path | None:
    for name in ("_CoqProject", "_CoqProject.in"):
        candidate = source_dir / name
        if candidate.is_file():
            return candidate
    return None


def _project_files(spec: ProjectSpec) -> list[Path]:
    files = []
    coq_project = _find_coq_project_file(spec.source_dir)
    if coq_project is not None:
        for raw_line in coq_project.read_text().splitlines():
            line = raw_line.strip()
            if line.endswith(".v") and not line.startswith("#") and (spec.source_dir / line).is_file():
                files.append(Path(line))
    if not files:
        files = sorted(
            path.relative_to(spec.source_dir)
            for path in spec.source_dir.rglob("*.v")
            if not any(part.startswith(".") for part in path.relative_to(spec.source_dir).parts)
        )
    return _topological_project_order(spec, files)


def _copy_project_files(
    spec: ProjectSpec,
    project_files: list[Path],
    project_workspace: Path,
) -> None:
    for relative in project_files:
        source = spec.source_dir / relative
        destination = project_workspace / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.is_file() and destination.read_bytes() == source.read_bytes():
            continue
        shutil.copy2(source, destination)


def _extract_tasks(
    *,
    spec: ProjectSpec,
    project_files: list[Path],
    project_workspace: Path,
    base_dir: Path,
    dependencies: dict[Path, list[Path]],
    limit: int,
) -> list[dict[str, object]]:
    extractor = TheoremBlockExtractor()
    tasks: list[dict[str, object]] = []
    tasks_dir = project_workspace / "agent_tasks"
    tasks_dir.mkdir(parents=True, exist_ok=True)
    task_id_counts: dict[str, int] = {}
    for relative in project_files:
        source_path = spec.source_dir / relative
        content = source_path.read_text()
        for theorem_name in _theorem_names(content):
            task_id = _dedupe_task_id(
                _task_id(spec.repo, relative, theorem_name),
                task_id_counts,
            )
            task_path = tasks_dir / f"{task_id}.v"
            try:
                prefix = extractor.truncate_through(content, theorem_name)
                block = extractor.find(prefix, theorem_name)
            except ValueError:
                continue
            statement = _statement_from_block(block.text)
            rendered = extractor.replace(
                prefix,
                theorem_name=theorem_name,
                statement=statement,
                proof=ADMITTED_PROOF,
            )
            if not task_path.is_file() or task_path.read_text() != rendered:
                task_path.write_text(rendered)
            tasks.append(
                {
                    "task_id": task_id,
                    "theorem_name": theorem_name,
                    "path": str(task_path.relative_to(base_dir)),
                    "source": f"CoqStoq {spec.repo}/{relative}",
                    "compile_before": [
                        str((Path(spec.repo) / dependency))
                        for dependency in dependencies.get(relative, [])
                    ],
                    "project_id": spec.repo,
                }
            )
            if limit and len(tasks) >= limit:
                return tasks
    return tasks


def _filter_compilable_tasks(
    *,
    tasks: list[dict[str, object]],
    workspace: Path,
    coqc_args: list[str],
    timeout_seconds: int,
) -> list[dict[str, object]]:
    kept = []
    compile_cache: dict[Path, bool] = {}
    for task in tasks:
        dependencies = [Path(str(item)) for item in task.get("compile_before", [])]
        if not _compile_all(
            workspace,
            coqc_args,
            dependencies,
            timeout_seconds,
            compile_cache,
        ):
            continue
        task_path = Path(str(task["path"]))
        relative_task = task_path.relative_to("workspace")
        if _compile_one(
            workspace,
            coqc_args,
            relative_task,
            timeout_seconds,
            compile_cache,
        ):
            kept.append(task)
    return kept


def _compile_all(
    workspace: Path,
    coqc_args: list[str],
    targets: list[Path],
    timeout_seconds: int,
    compile_cache: dict[Path, bool],
) -> bool:
    for target in targets:
        if not _compile_one(workspace, coqc_args, target, timeout_seconds, compile_cache):
            return False
    return True


def _compile_one(
    workspace: Path,
    coqc_args: list[str],
    target: Path,
    timeout_seconds: int,
    compile_cache: dict[Path, bool],
) -> bool:
    if target in compile_cache:
        return compile_cache[target]
    src = workspace / target
    vo = src.with_suffix(".vo")
    if vo.is_file() and (not src.is_file() or vo.stat().st_mtime >= src.stat().st_mtime - 1e-6):
        compile_cache[target] = True
        return True
    try:
        result = subprocess.run(
            [require_coqc(), *coqc_args, str(target)],
            cwd=workspace,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
    except subprocess.TimeoutExpired:
        compile_cache[target] = False
        return False
    compile_cache[target] = result.returncode == 0
    return compile_cache[target]


def _dependency_closure(
    spec: ProjectSpec,
    project_files: list[Path],
) -> dict[Path, list[Path]]:
    direct = _direct_dependencies(spec, project_files)
    topo_order = _topological_order(project_files, direct)
    order = {path: index for index, path in enumerate(topo_order)}
    result: dict[Path, list[Path]] = {}
    for path in project_files:
        seen: set[Path] = set()
        stack = list(direct.get(path, []))
        while stack:
            dependency = stack.pop()
            if dependency in seen:
                continue
            seen.add(dependency)
            stack.extend(direct.get(dependency, []))
        result[path] = sorted(seen, key=lambda item: order.get(item, 10_000))
    return result


def _topological_project_order(spec: ProjectSpec, project_files: list[Path]) -> list[Path]:
    direct = _direct_dependencies(spec, project_files)
    return _topological_order(project_files, direct)


def _topological_order(
    project_files: list[Path],
    direct: dict[Path, list[Path]],
) -> list[Path]:
    known = set(project_files)
    visiting: set[Path] = set()
    visited: set[Path] = set()
    ordered: list[Path] = []

    def visit(path: Path) -> None:
        if path in visited:
            return
        if path in visiting:
            return
        visiting.add(path)
        for dependency in direct.get(path, []):
            if dependency in known:
                visit(dependency)
        visiting.remove(path)
        visited.add(path)
        ordered.append(path)

    for path in project_files:
        visit(path)
    return ordered


def _direct_dependencies(
    spec: ProjectSpec,
    project_files: list[Path],
) -> dict[Path, list[Path]]:
    make_deps = spec.source_dir / ".Makefile.coq.d"
    known = set(project_files)
    result = {path: [] for path in project_files}
    dep_text = ""
    if make_deps.is_file():
        dep_text = make_deps.read_text()
    else:
        coqdep = shutil.which("coqdep")
        if coqdep and project_files:
            cmd = [
                coqdep,
                spec.rocq_root_flag,
                str(spec.rocq_root),
                spec.logical_name,
                *[str(p) for p in project_files],
            ]
            completed = subprocess.run(
                cmd,
                cwd=spec.source_dir,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            dep_text = completed.stdout or ""
    if not dep_text:
        return result
    # Handle backslash-continued lines emitted by coqdep
    dep_text = dep_text.replace("\\\n", " ")
    pattern = re.compile(r"^(?P<target>[^:\s]+)\.vo\b.*:\s*(?P<deps>.*)$")
    for line in dep_text.splitlines():
        match = pattern.match(line)
        if not match:
            continue
        target = Path(match.group("target") + ".v")
        if target not in known:
            continue
        deps = []
        for token in match.group("deps").split():
            if token.endswith(".v"):
                dependency = Path(token)
            elif token.endswith(".vo"):
                dependency = Path(token[:-3] + ".v")
            else:
                continue
            if dependency in known and dependency != target and dependency not in deps:
                deps.append(dependency)
        result[target] = deps
    return result


def _theorem_names(content: str) -> list[str]:
    names = []
    for line in _mask_rocq_comments(content).splitlines():
        match = THEOREM_HEAD_RE.match(line)
        if match:
            names.append(match.group("name"))
    return names


def _mask_rocq_comments(content: str) -> str:
    result: list[str] = []
    depth = 0
    index = 0
    while index < len(content):
        pair = content[index : index + 2]
        if pair == "(*":
            depth += 1
            result.extend("  ")
            index += 2
            continue
        if pair == "*)" and depth:
            depth -= 1
            result.extend("  ")
            index += 2
            continue
        char = content[index]
        result.append("\n" if char == "\n" else (" " if depth else char))
        index += 1
    return "".join(result)


def _statement_from_block(block: str) -> str:
    lines = block.splitlines()
    proof_start = len(lines)
    for index, line in enumerate(lines):
        if re.match(r"^\s*Proof\b", line):
            proof_start = index
            break
        if line.rstrip().endswith("."):
            proof_start = index + 1
            break
    return "\n".join(lines[:proof_start]).strip()


def _task_id(repo: str, relative: Path, theorem_name: str) -> str:
    stem = "__".join(relative.with_suffix("").parts)
    return re.sub(r"[^A-Za-z0-9_]+", "_", f"{repo}__{stem}__{theorem_name}")


def _dedupe_task_id(task_id: str, counts: dict[str, int]) -> str:
    count = counts.get(task_id, 0) + 1
    counts[task_id] = count
    return task_id if count == 1 else f"{task_id}__dup{count:02d}"


def _safe_logical_name(repo: str) -> str:
    parts = [part for part in re.split(r"[^A-Za-z0-9]+", repo) if part]
    return "".join(part.capitalize() for part in parts) or "CoqStoq"


if __name__ == "__main__":
    main()
