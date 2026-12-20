#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

STAGES = (
    "prepare",
    "rq1",
    "collect",
    "complete-candidates",
    "pairs",
    "events",
    "repair",
    "analyze",
    "repair-dataset",
)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Run full-849 VeruSAGE maintainability data construction."
    )
    parser.add_argument(
        "--stage",
        choices=[*STAGES, "all"],
        default="all",
        help="Run one stage or the complete pipeline.",
    )
    parser.add_argument(
        "--dataset-dir",
        type=Path,
        default=Path("benchmarks/verusage-maintainability-full-849"),
    )
    parser.add_argument(
        "--source-root",
        type=Path,
        default=None,
        help="Official VeruSAGE-Bench root; used by stage prepare.",
    )
    parser.add_argument(
        "--output-root",
        type=Path,
        default=Path("datasets/maintainability-rq/verusage-full-849"),
    )
    parser.add_argument("--samples", type=int, default=2)
    parser.add_argument("--candidate-budget", type=int, default=5, help="Maximum candidate attempts per task, including initial samples")
    parser.add_argument("--completion-task-limit", type=int, default=128, help="Maximum tasks selected per candidate-completion dispatch")
    parser.add_argument("--min-unique-verified", type=int, default=5)
    parser.add_argument("--max-pairs-per-task", type=int, help="Optional limit after duplicate removal")
    parser.add_argument("--events-per-task", type=int, default=4)
    parser.add_argument("--task-limit", type=int, default=None)
    parser.add_argument("--task-name", type=str, default=None)
    parser.add_argument("--rq1-parallel", type=int, default=8)
    parser.add_argument("--rq2-parallel", type=int, default=8)
    parser.add_argument("--task-timeout", type=int, default=300)
    parser.add_argument("--event-timeout", type=int, default=300)
    parser.add_argument("--repair-timeout", type=int, default=300)
    parser.add_argument("--verus-timeout", type=int, default=90)
    parser.add_argument(
        "--agent",
        choices=["claude-code", "codex-cli", "opencode"],
        default="codex-cli",
    )
    parser.add_argument("--model")
    parser.add_argument("--reasoning-effort", choices=["low", "medium", "high", "xhigh"], default="high")
    parser.add_argument("--output-model-label")
    parser.add_argument("--verus-path", default=None)
    parser.add_argument("--overwrite-events", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--overwrite-repair", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--overwrite-benchmark", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    if min(args.task_timeout, args.event_timeout, args.repair_timeout) < 1:
        parser.error("Agent timeouts must be positive")
    args.model = args.model or {
        "claude-code": "claude-sonnet-4-6",
        "opencode": "openrouter/deepseek/deepseek-v4-flash",
    }.get(args.agent, "gpt-5.5")
    args.output_model_label = args.output_model_label or (
        "codex-gpt55" if args.model == "gpt-5.5" else args.model.split("/")[-1]
    )
    if not args.agent.startswith("codex"):
        args.reasoning_effort = None
    if args.samples < 1 or args.candidate_budget < args.samples:
        parser.error("candidate-budget must be at least the positive initial sample count")
    if not 2 <= args.min_unique_verified <= args.candidate_budget:
        parser.error("min-unique-verified must be between 2 and candidate-budget")

    project_root = _project_root()
    _ensure_project_pythonpath(project_root)
    dataset_dir = _resolve(project_root, args.dataset_dir)
    output_root = _resolve(project_root, args.output_root)
    paths = _paths(output_root)
    selected_stages = list(STAGES) if args.stage == "all" else [args.stage]

    if not args.dry_run:
        _write_run_config(output_root, args, selected_stages)
    for stage in selected_stages:
        print(f"\n== {stage} ==")
        if stage == "prepare":
            _stage_prepare(dataset_dir, args)
        elif stage == "rq1":
            _stage_rq1(project_root, dataset_dir, paths, args)
        elif stage == "collect":
            _stage_collect(project_root, paths, args)
        elif stage == "complete-candidates":
            _stage_complete_candidates(project_root, dataset_dir, paths, args)
        elif stage == "pairs":
            _stage_pairs(project_root, paths, args)
        elif stage == "events":
            _stage_events(project_root, dataset_dir, paths, args)
        elif stage == "repair":
            _stage_repair(project_root, paths, args)
        elif stage == "analyze":
            _stage_analyze(project_root, paths, args)
        elif stage == "repair-dataset":
            _stage_repair_dataset(project_root, paths, args)
        else:
            raise ValueError(stage)
    if not args.dry_run:
        _write_summary(paths)


def _stage_prepare(dataset_dir: Path, args: argparse.Namespace) -> None:
    from prepare_verusage_full_849 import prepare_verusage_full_849

    if (dataset_dir / "manifest.json").is_file() and not args.overwrite_benchmark:
        print(
            f"Benchmark already prepared at {dataset_dir}; "
            "pass --overwrite-benchmark to rebuild it."
        )
        return
    if args.source_root is None:
        raise SystemExit("Pass --source-root to rebuild the VeruSAGE benchmark.")
    source_root = args.source_root.resolve()
    if args.dry_run:
        print(f"Would prepare {dataset_dir} from {source_root}")
        return
    manifest = prepare_verusage_full_849(
        source_root=source_root,
        output_dir=dataset_dir,
        overwrite=args.overwrite_benchmark,
    )
    print(f"Prepared {manifest['total_tasks']} tasks at {dataset_dir}")


def _stage_rq1(
    project_root: Path,
    dataset_dir: Path,
    paths: dict[str, Path],
    args: argparse.Namespace,
) -> None:
    command = [
        *maint_cmd(),
        "rq1-run-samples",
        "--dataset-dir",
        rel(project_root, dataset_dir),
        "--output-dir",
        rel(project_root, paths["rq1"]),
        "--samples",
        str(args.samples),
        "--parallel",
        str(args.rq1_parallel),
        "--task-timeout",
        str(args.task_timeout),
        "--verus-timeout",
        str(args.verus_timeout),
        "--agent",
        args.agent,
        "--output-model-label",
        args.output_model_label,
    ]
    command.extend(["--model", args.model])
    if args.reasoning_effort:
        command.extend(["--reasoning-effort", args.reasoning_effort])
    if args.verus_path:
        command.extend(["--verus-path", args.verus_path])
    if args.task_limit is not None:
        command.extend(["--task-limit", str(args.task_limit)])
    if args.task_name:
        command.extend(["--task-name", args.task_name])
    run(command, dry_run=args.dry_run)


def _stage_collect(project_root: Path, paths: dict[str, Path], args: argparse.Namespace) -> None:
    command = [
        *maint_cmd(),
        "rq1-collect",
        "--runs-manifest",
        rel(project_root, paths["rq1"] / "rq1_runs.json"),
        "--output-dir",
        rel(project_root, paths["rq1"]),
    ]
    run(command, dry_run=args.dry_run)


def _stage_complete_candidates(
    project_root: Path,
    dataset_dir: Path,
    paths: dict[str, Path],
    args: argparse.Namespace,
) -> None:
    variants_path = paths["rq1"] / "variants.json"
    if args.dry_run and not variants_path.is_file():
        print(f"Would complete candidate pools up to {args.candidate_budget} attempts per task")
        return
    from proofgauge_verus.analysis.maintainability_rq import select_candidate_completion_tasks

    while True:
        before = json.loads(variants_path.read_text())
        targets = select_candidate_completion_tasks(
            variants_path=variants_path,
            dataset_manifest_path=dataset_dir / "manifest.json",
            max_tasks=args.completion_task_limit,
            min_unique_verified=args.min_unique_verified,
            max_candidate_attempts=args.candidate_budget,
        )
        if not targets:
            return
        print(f"Completing candidate pools for {len(targets)} task(s)")
        command = [
            *maint_cmd(), "rq1-complete-candidates",
            "--dataset-dir", rel(project_root, dataset_dir),
            "--output-dir", rel(project_root, paths["rq1"]),
            "--no-auto-target", "--samples", "1",
            "--parallel", str(args.rq1_parallel),
            "--task-timeout", str(args.task_timeout),
            "--verus-timeout", str(args.verus_timeout),
            "--agent", args.agent,
            "--output-model-label", args.output_model_label,
        ]
        for record in targets:
            command.extend(["--task-name", str(record["task"])])
        command.extend(["--model", args.model])
        if args.reasoning_effort:
            command.extend(["--reasoning-effort", args.reasoning_effort])
        if args.verus_path:
            command.extend(["--verus-path", args.verus_path])
        run(command, dry_run=args.dry_run)
        if args.dry_run:
            return
        after = json.loads(variants_path.read_text())
        if len(after.get("variants", [])) <= len(before.get("variants", [])):
            raise RuntimeError("Candidate completion made no progress; inspect generation results")


def _stage_pairs(project_root: Path, paths: dict[str, Path], args: argparse.Namespace) -> None:
    command = [
        *maint_cmd(),
        "rq2-build-pairs",
        "--variants-path",
        rel(project_root, paths["rq1"] / "variants.json"),
        "--output-dir",
        rel(project_root, paths["pairs"]),
    ]
    if args.max_pairs_per_task is not None:
        command.extend(["--max-pairs-per-task", str(args.max_pairs_per_task)])
    run(command, dry_run=args.dry_run)
    if not args.dry_run:
        _write_variants_for_paired_tasks(
            variants_path=paths["rq1"] / "variants.json",
            pairs_path=paths["pairs"] / "pairs.json",
            output_path=paths["rq1"] / "variants_for_rq2.json",
        )


def _stage_events(
    project_root: Path,
    dataset_dir: Path,
    paths: dict[str, Path],
    args: argparse.Namespace,
) -> None:
    command = [
        *maint_cmd(),
        "rq2-generate-events",
        "--variants-path",
        rel(project_root, paths["rq1"] / "variants_for_rq2.json"),
        "--dataset-dir",
        rel(project_root, dataset_dir),
        "--output-dir",
        rel(project_root, paths["events"]),
        "--events-per-task",
        str(args.events_per_task),
        "--parallel",
        str(args.rq2_parallel),
        "--task-timeout",
        str(args.event_timeout),
        "--verus-timeout",
        str(args.verus_timeout),
        "--agent",
        args.agent,
    ]
    command.extend(["--model", args.model])
    if args.reasoning_effort:
        command.extend(["--reasoning-effort", args.reasoning_effort])
    if args.verus_path:
        command.extend(["--verus-path", args.verus_path])
    if args.overwrite_events:
        command.append("--overwrite")
    run(command, dry_run=args.dry_run)


def _stage_repair(project_root: Path, paths: dict[str, Path], args: argparse.Namespace) -> None:
    command = [
        *maint_cmd(),
        "rq2-repair-events",
        "--pairs-dir",
        rel(project_root, paths["pairs"]),
        "--events-dir",
        rel(project_root, paths["events"]),
        "--output-dir",
        rel(project_root, paths["repair"]),
        "--parallel",
        str(args.rq2_parallel),
        "--task-timeout",
        str(args.repair_timeout),
        "--verus-timeout",
        str(args.verus_timeout),
        "--agent",
        args.agent,
    ]
    command.extend(["--model", args.model])
    if args.reasoning_effort:
        command.extend(["--reasoning-effort", args.reasoning_effort])
    if args.verus_path:
        command.extend(["--verus-path", args.verus_path])
    if args.overwrite_repair:
        command.append("--overwrite")
    run(command, dry_run=args.dry_run)


def _stage_analyze(project_root: Path, paths: dict[str, Path], args: argparse.Namespace) -> None:
    _ = args
    command = [
        *maint_cmd(),
        "rq2-analyze",
        "--pairs-dir",
        rel(project_root, paths["pairs"]),
        "--repair-path",
        rel(project_root, paths["repair"] / "repair_results.json"),
        "--output-dir",
        rel(project_root, paths["analysis"]),
    ]
    run(command, dry_run=args.dry_run)


def _stage_repair_dataset(
    project_root: Path,
    paths: dict[str, Path],
    args: argparse.Namespace,
) -> None:
    _ = args
    command = [
        sys.executable,
        "scripts/build_repair_dataset.py",
        "--label-strategy",
        "proof_adaptation_lines",
        "--repair-results",
        rel(project_root, paths["repair"] / "repair_results.json"),
        "--pairs",
        rel(project_root, paths["pairs"] / "pairs.json"),
        "--output-dir",
        rel(project_root, paths["analysis"]),
        "--tag",
        "full849",
    ]
    run(command, dry_run=args.dry_run)


def _write_variants_for_paired_tasks(
    *,
    variants_path: Path,
    pairs_path: Path,
    output_path: Path,
) -> None:
    variants_payload = read_json(variants_path)
    pairs_payload = read_json(pairs_path)
    pair_tasks = {
        str(pair["task"])
        for pair in pairs_payload.get("pairs", [])
        if pair.get("task")
    }
    filtered = [
        variant
        for variant in variants_payload.get("variants", [])
        if str(variant.get("task")) in pair_tasks
    ]
    payload = {
        **variants_payload,
        "variants": filtered,
        "summary": {
            **variants_payload.get("summary", {}),
            "filtered_for_rq2_tasks": sorted(pair_tasks),
            "filtered_variant_count": len(filtered),
        },
    }
    write_json(output_path, payload)
    print(f"Wrote {output_path} for {len(pair_tasks)} paired task(s)")


def _write_run_config(
    output_root: Path,
    args: argparse.Namespace,
    selected_stages: list[str],
) -> None:
    output_root.mkdir(parents=True, exist_ok=True)
    payload = {
        "created_at": datetime.now(UTC).isoformat(),
        "selected_stages": selected_stages,
        "args": {
            key: str(value) if isinstance(value, Path) else value
            for key, value in vars(args).items()
        },
    }
    write_json(output_root / "run_config.json", payload)


def _write_summary(paths: dict[str, Path]) -> None:
    summary: dict[str, Any] = {}
    for key, path in {
        "rq1": paths["rq1"] / "rq1_variance.json",
        "pairs": paths["pairs"] / "manifest.json",
        "events": paths["events"] / "manifest.json",
        "repair": paths["repair"] / "repair_results.json",
    }.items():
        if not path.is_file():
            continue
        payload = read_json(path)
        summary[key] = payload.get("summary", payload)
    write_json(paths["root"] / "pipeline_summary.json", summary)
    print(f"Summary: {paths['root'] / 'pipeline_summary.json'}")


def _paths(output_root: Path) -> dict[str, Path]:
    return {
        "root": output_root,
        "rq1": output_root / "rq1",
        "pairs": output_root / "rq2-pairs",
        "events": output_root / "rq2-events",
        "repair": output_root / "rq2-event-repair",
        "analysis": output_root / "rq2-analysis",
    }


def maint_cmd() -> list[str]:
    return [sys.executable, "-m", "proofgauge_verus.cli.main", "maintainability"]


def run(command: list[str], *, dry_run: bool) -> None:
    print("+ " + " ".join(command))
    if dry_run:
        return
    subprocess.run(command, check=True, cwd=_project_root())


def read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def rel(project_root: Path, path: Path) -> str:
    path = path if path.is_absolute() else project_root / path
    try:
        return str(path.relative_to(project_root))
    except ValueError:
        return str(path)


def _resolve(project_root: Path, path: Path) -> Path:
    return path if path.is_absolute() else project_root / path


def _project_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _ensure_project_pythonpath(project_root: Path) -> None:
    src = str(project_root / "src")
    existing = os.environ.get("PYTHONPATH", "")
    parts = [part for part in existing.split(os.pathsep) if part]
    if src not in parts:
        os.environ["PYTHONPATH"] = os.pathsep.join([src, *parts])
    if src not in sys.path:
        sys.path.insert(0, src)


if __name__ == "__main__":
    main()
