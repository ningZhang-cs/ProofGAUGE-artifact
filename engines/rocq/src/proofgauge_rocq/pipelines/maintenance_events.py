from __future__ import annotations

import difflib
import json
import shutil
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofgauge_rocq.analysis.event_checks import precheck_passes
from proofgauge_rocq.analysis.proof_diversity import normalize_proof_block, theorem_block
from proofgauge_rocq.agents.factory import create_agent
from proofgauge_rocq.analysis.safety import find_unsound_escapes
from proofgauge_rocq.core.json_io import read_json, write_json
from proofgauge_rocq.core.models import (
    ALLOWED_CHANGE_TYPES,
    AgentConfig,
    AgentTaskSpec,
    RocqProjectConfig,
    PipelineConfig,
)
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor
from proofgauge_rocq.pipelines.event_appliers import EventApplierFactory
from proofgauge_rocq.runners.verifier import RocqVerifier, copy_coq_dependency


PAPER_CHANGE_TYPES = [
    "contract-evolution",
    "exec-behavior-evolution",
    "boundary-case-support",
    "representation-refactoring",
]
EVENT_REQUIRED_FIELDS = {
    "event_id",
    "task_id",
    "title",
    "intent",
    "change_type",
    "expected_behavior",
    "changed_symbols",
}


@dataclass(frozen=True)
class AgentEventGenerationConfig:
    base_config_path: Path
    rq1_json_path: Path
    output_config_path: Path
    events_per_task: int = 1
    max_workers: int = 1
    limit: int = 0
    agent_type: str | None = None
    reasoning_effort: str | None = None
    model: str | None = None
    timeout_seconds: int | None = None
    balance_change_types: bool = True
    overwrite: bool = False
    change_plan_path: Path | None = None


class AgentRocqMaintenanceEventGenerator:
    def generate(self, config: AgentEventGenerationConfig) -> dict[str, Any]:
        base_config_path = config.base_config_path.resolve()
        rq1_json_path = config.rq1_json_path.resolve()
        output_config_path = config.output_config_path.resolve()
        output_dir = output_config_path.parent
        if config.overwrite and (
            _path_contains(output_dir, base_config_path)
            or _path_contains(output_dir, rq1_json_path)
        ):
            raise ValueError(
                "--overwrite would remove the base/RQ1 run directory. "
                "Write RQ2 event outputs into a dedicated subdirectory, e.g. "
                "`$RUN/rq2_events_top80/rq2_event_config.json`."
            )
        if output_dir.exists() and config.overwrite:
            shutil.rmtree(output_dir)
        output_dir.mkdir(parents=True, exist_ok=True)

        base_raw = read_json(base_config_path)
        base = PipelineConfig.from_dict(base_raw, base_dir=base_config_path.parent)
        change_plan = (
            _read_change_plan(config.change_plan_path)
            if config.change_plan_path is not None
            else None
        )
        variants = _successful_variants_for_config(
            read_json(rq1_json_path),
            base_raw,
            rq1_json_path.parent,
        )
        variants_by_task: dict[str, list[dict[str, Any]]] = {}
        for variant in variants:
            variants_by_task.setdefault(str(variant["task_id"]), []).append(variant)

        variants_by_task = {task: items for task, items in variants_by_task.items() if len(items) >= 2}
        variants = [variant for items in variants_by_task.values() for variant in items]
        selected = _select_tasks(
            base,
            set(variants_by_task),
            limit=config.limit,
            task_ids=(
                list(change_plan["tasks"].keys())
                if change_plan is not None
                else None
            ),
        )
        if not selected:
            raise ValueError("No tasks with two distinct verified variants.")
        if config.events_per_task <= 0:
            raise ValueError("events_per_task must be positive.")
        events_root = output_dir / "events"
        rejected_root = output_dir / "rejected_events"
        streams_root = output_dir / "event_streams"
        workspaces_root = output_dir / "event_workspaces"
        for path in (events_root, rejected_root, streams_root, workspaces_root):
            path.mkdir(parents=True, exist_ok=True)

        agent_config = _agent_config(base.agent, config)
        assignments = (
            _category_assignments_from_plan(selected, change_plan)
            if change_plan is not None
            else _category_assignments(
                selected,
                events_per_task=config.events_per_task,
                balance_change_types=config.balance_change_types,
            )
        )
        records = _parallel_map(
            assignments,
            lambda item: self._generate_for_task(
                task=item["task"],
                target_change_types=item["target_change_types"],
                base=base,
                base_config_path=base_config_path,
                output_config_path=output_config_path,
                events_root=events_root,
                rejected_root=rejected_root,
                streams_root=streams_root,
                workspaces_root=workspaces_root,
                variants_by_task=variants_by_task,
                agent_config=agent_config,
                event_id_prefix=(
                    str(change_plan.get("event_id_prefix"))
                    if change_plan is not None and change_plan.get("event_id_prefix")
                    else None
                ),
            ),
            max_workers=config.max_workers,
        )
        flat_records = [record for group in records for record in group]
        valid_records = [record for record in flat_records if record["valid"] is True]
        event_specs = [
            _public_event_spec(record, output_config_path.parent)
            for record in valid_records
        ]
        project_config = {
            **base_raw.get("project", {}),
            "root": str(_relative_or_absolute(base.project.root, output_config_path.parent)),
        }
        hidden_oracles = {
            record["event_id"]: record["oracle_path"]
            for record in valid_records
        }
        rq2_config = {
            **base_raw,
            "dataset_id": base_raw.get("dataset_id", "coqstoq") + "-agent-events",
            "agent": agent_config.__dict__,
            "project": project_config,
            "repair_strategy": (
                _agent_config_type(agent_config.type)
            ),
            "variants": variants,
            "events": event_specs,
        }
        rq2_config.pop("agent_tasks", None)
        write_json(output_config_path, rq2_config)
        manifest = {
            "summary": {
                "tasks": len(selected),
                "events_per_task": config.events_per_task,
                "balance_change_types": config.balance_change_types,
                "generated_events": len(flat_records),
                "valid_events": len(valid_records),
                "rejected_events": len(flat_records) - len(valid_records),
                "target_change_type_counts": _count_targets(assignments),
                "valid_change_type_counts": _count_valid_change_types(valid_records),
                "generation_mode": "variant_blind",
                "agent_type": agent_config.type,
                "model": agent_config.model,
                "reasoning_effort": agent_config.reasoning_effort,
                "timeout_seconds": agent_config.timeout_seconds,
                "max_workers": config.max_workers,
                "change_plan": str(config.change_plan_path) if config.change_plan_path else None,
            },
            "base_config": str(base_config_path),
            "rq1_json": str(rq1_json_path),
            "output_config": str(output_config_path),
            "oracle_policy": (
                "oracle_verified.v is used only for event feasibility validation; "
                "it is not included in the public RQ2 config or repair workspaces."
            ),
            "hidden_oracles": hidden_oracles,
            "events": flat_records,
        }
        write_json(output_config_path.with_suffix(".manifest.json"), manifest)
        return manifest

    def _generate_for_task(
        self,
        *,
        task: AgentTaskSpec,
        target_change_types: list[str],
        base: PipelineConfig,
        base_config_path: Path,
        output_config_path: Path,
        events_root: Path,
        rejected_root: Path,
        streams_root: Path,
        workspaces_root: Path,
        variants_by_task: dict[str, list[dict[str, Any]]],
        agent_config: AgentConfig,
        event_id_prefix: str | None = None,
    ) -> list[dict[str, Any]]:
        ckpt_dir = streams_root.parent / "task_records"
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        ckpt_path = ckpt_dir / f"{_safe_slug(task.task_id)}__{event_id_prefix or 'init'}.json"
        if ckpt_path.is_file():
            return read_json(ckpt_path)
        workspace = workspaces_root / _safe_slug(f"eventgen__{task.task_id}")
        if workspace.exists():
            shutil.rmtree(workspace)
        workspace.mkdir(parents=True)
        shutil.copy2(task.path, workspace / "task.v")
        shutil.copy2(task.path, workspace / "base_task.v")
        for dependency in task.compile_before or base.project.compile_before:
            copy_coq_dependency(base.project.root, workspace, dependency)
        (workspace / "events").mkdir()
        (workspace / "EVENT_INSTRUCTIONS.md").write_text(
            _event_generation_instructions(
                task=task,
                project=base.project,
                target_change_types=target_change_types,
            )
        )

        agent = create_agent(agent_config)
        stream_path = streams_root / f"{_safe_slug(task.task_id)}.{_agent_prefix(agent_config)}.stream.jsonl"
        run = agent.run(
            prompt=_event_generation_prompt(
                task=task,
                project=base.project,
                target_change_types=target_change_types,
            ),
            workdir=workspace,
            stream_path=stream_path,
            last_message_path=stream_path.with_suffix(".last.txt"),
        )

        records = []
        for index, event_json in enumerate(sorted((workspace / "events").glob("*/event.json"))):
            source_dir = event_json.parent
            event_id = _event_id_from_json(event_json, fallback=f"event_{index + 1:02d}")
            expected_change_type = (
                target_change_types[index] if index < len(target_change_types) else None
            )
            target_dir = events_root / _safe_slug(f"{task.task_id}__{event_id}")
            if target_dir.exists():
                shutil.rmtree(target_dir)
            shutil.copytree(source_dir, target_dir)
            shutil.copy2(task.path, target_dir / "base_task.v")
            for dependency in task.compile_before or base.project.compile_before:
                copy_coq_dependency(base.project.root, target_dir, dependency)

            validation = MaintenanceEventValidator(base.project).validate_event(
                target_dir,
                task=task,
                base_task_path=task.path,
                expected_change_types=(
                    [expected_change_type] if expected_change_type is not None else []
                ),
            )
            if event_id_prefix:
                validation["event_id"] = _completion_event_id(
                    task.task_id,
                    event_id_prefix,
                    index + 1,
                )
            pre_repair_check = _pre_repair_check(
                project=base.project,
                event_record={
                    **validation,
                    "task_id": task.task_id,
                    "theorem_name": task.theorem_name,
                },
                variants=variants_by_task.get(task.task_id, []),
                fallback_compile_before=task.compile_before or base.project.compile_before,
            )
            validation["pre_repair_check"] = pre_repair_check
            if not precheck_passes(
                len(variants_by_task.get(task.task_id, [])),
                pre_repair_check.get("failing_variants", 0),
                pre_repair_check.get("passing_variants", 0),
            ):
                validation["valid"] = False
                validation["issues"].append(
                    "pre-repair check incomplete or no verified variant failed"
                )
            if expected_change_type is None:
                validation["valid"] = False
                validation["issues"].append(
                    "agent produced more events than the assigned balanced quota"
                )
            if not validation["valid"]:
                rejected_dir = rejected_root / target_dir.name
                if rejected_dir.exists():
                    shutil.rmtree(rejected_dir)
                shutil.move(str(target_dir), str(rejected_dir))
                validation["event_dir"] = str(rejected_dir)
                validation["changed_task_path"] = str(rejected_dir / "changed_task.v")
                validation["oracle_path"] = str(rejected_dir / "oracle_verified.v")
                validation["patch_path"] = str(rejected_dir / "patch.diff")
            records.append(
                {
                    **validation,
                    "task_id": task.task_id,
                    "theorem_name": task.theorem_name,
                    "agent_run": run.to_dict(),
                    "base_config": str(base_config_path),
                    "public_config_base": str(output_config_path.parent),
                }
            )
        if not records:
            records.append(
                {
                    "event_id": f"{task.task_id}__no_event",
                    "task_id": task.task_id,
                    "theorem_name": task.theorem_name,
                    "valid": False,
                    "issues": ["agent produced no event.json files"],
                    "event_dir": str(workspace / "events"),
                    "agent_run": run.to_dict(),
                    "base_config": str(base_config_path),
                    "public_config_base": str(output_config_path.parent),
                }
            )
        write_json(ckpt_path, records)
        return records


class MaintenanceEventValidator:
    def __init__(self, project: RocqProjectConfig, *, min_changed_lines: int = 1):
        self._project = project
        self._extractor = TheoremBlockExtractor()
        self._min_changed_lines = min_changed_lines

    def validate_event(
        self,
        event_dir: Path,
        *,
        task: AgentTaskSpec,
        base_task_path: Path,
        expected_change_types: list[str] | None = None,
    ) -> dict[str, Any]:
        event_json = event_dir / "event.json"
        changed_task = event_dir / "changed_task.v"
        oracle = event_dir / "oracle_verified.v"
        patch = event_dir / "patch.diff"
        issues: list[str] = []
        data: dict[str, Any] = {}
        if event_json.is_file():
            try:
                data = json.loads(event_json.read_text())
            except json.JSONDecodeError as exc:
                issues.append(f"event.json is not valid JSON: {exc}")
        else:
            issues.append("missing event.json")
        missing = sorted(EVENT_REQUIRED_FIELDS - set(data))
        if missing:
            issues.append(f"event.json missing required fields: {missing}")
        if data.get("change_type") not in ALLOWED_CHANGE_TYPES:
            issues.append("event.json has unsupported change_type")
        if expected_change_types and data.get("change_type") not in expected_change_types:
            issues.append(
                "event.json change_type does not match the assigned balanced quota: "
                + ", ".join(expected_change_types)
            )
        if isinstance(data.get("intent"), str) and len(data["intent"].strip()) < 30:
            issues.append("event intent is too short to audit")

        for path, label in ((changed_task, "changed_task.v"), (oracle, "oracle_verified.v")):
            if not path.is_file():
                issues.append(f"missing {label}")
            elif not path.read_text().strip():
                issues.append(f"{label} is empty")
        if not patch.is_file():
            issues.append("missing patch.diff")

        base_text = base_task_path.read_text() if base_task_path.is_file() else ""
        changed_text = changed_task.read_text() if changed_task.is_file() else ""
        oracle_text = oracle.read_text() if oracle.is_file() else ""
        diff = _diff_stats(base_text, changed_text)
        if changed_task.is_file() and diff["changed_lines"] < self._min_changed_lines:
            issues.append("changed_task.v is too close to base_task.v")
        if _looks_proof_only_diff(base_text, changed_text):
            issues.append("event appears proof-only instead of a maintenance change")
        for escape in _new_escapes(base_text, oracle_text):
            issues.append(f"oracle introduces disallowed Coq escape: {escape}")

        statement = ""
        try:
            statement = _statement_from_block(
                self._extractor.find(changed_text, task.theorem_name).text
            )
        except ValueError:
            issues.append(f"changed_task.v does not contain theorem {task.theorem_name}")
        try:
            self._extractor.find(oracle_text, task.theorem_name)
        except ValueError:
            issues.append(f"oracle_verified.v does not contain theorem {task.theorem_name}")

        oracle_result = None
        if oracle.is_file():
            oracle_result = self._verify_oracle(event_dir, oracle, task).to_dict()
            if oracle_result.get("success") is not True:
                issues.append("oracle_verified.v does not verify")

        event_id = str(data.get("event_id") or event_dir.name)
        changed_symbols = [
            str(item)
            for item in data.get("changed_symbols", [])
            if isinstance(item, (str, int, float))
        ]
        if not changed_symbols:
            changed_symbols = [task.theorem_name]
        return {
            "event_id": event_id,
            "event_dir": str(event_dir),
            "valid": not issues,
            "issues": issues,
            "title": data.get("title"),
            "intent": data.get("intent"),
            "description": data.get("intent") or data.get("title") or event_id,
            "change_type": data.get("change_type"),
            "expected_behavior": data.get("expected_behavior"),
            "changed_symbols": changed_symbols,
            "difficulty": data.get("difficulty"),
            "why_realistic": data.get("why_realistic"),
            "changed_task_path": str(changed_task),
            "oracle_path": str(oracle),
            "patch_path": str(patch),
            "statement": statement,
            "changed_diff": diff,
            "oracle_coqc": oracle_result,
        }

    def _verify_oracle(self, event_dir: Path, oracle: Path, task: AgentTaskSpec):
        project = RocqProjectConfig(
            root=event_dir,
            coqc_args=self._project.coqc_args,
            compile_before=task.compile_before or self._project.compile_before,
            timeout_seconds=self._project.timeout_seconds,
        )
        verifier = RocqVerifier(project)
        for result in verifier.compile_dependencies():
            if result.success is not True:
                return result
        return verifier.verify_relative(oracle.relative_to(event_dir))


def _select_tasks(
    base: PipelineConfig,
    successful_task_ids: set[str],
    *,
    limit: int,
    task_ids: list[str] | None = None,
) -> list[AgentTaskSpec]:
    requested_ids = set(task_ids) if task_ids is not None else None
    tasks = [
        task
        for task in base.agent_tasks
        if task.task_id in successful_task_ids
        and (requested_ids is None or task.task_id in requested_ids)
    ]
    return tasks[:limit] if limit else tasks


def _read_change_plan(path: Path) -> dict[str, Any]:
    raw = read_json(path)
    tasks = raw.get("tasks")
    if not isinstance(tasks, dict) or not tasks:
        raise ValueError("change plan must contain a non-empty `tasks` object")
    normalized: dict[str, list[str]] = {}
    for task_id, change_types in tasks.items():
        if not isinstance(change_types, list) or not change_types:
            raise ValueError(f"change plan task {task_id} has no change types")
        normalized[str(task_id)] = []
        for change_type in change_types:
            change_type = str(change_type)
            if change_type not in ALLOWED_CHANGE_TYPES:
                raise ValueError(f"unsupported change type in change plan: {change_type}")
            normalized[str(task_id)].append(change_type)
    return {**raw, "tasks": normalized}


def _category_assignments_from_plan(
    tasks: list[AgentTaskSpec],
    plan: dict[str, Any],
) -> list[dict[str, Any]]:
    by_id = {task.task_id: task for task in tasks}
    assignments = []
    for task_id, change_types in plan["tasks"].items():
        task = by_id.get(task_id)
        if task is None:
            continue
        assignments.append({"task": task, "target_change_types": list(change_types)})
    return assignments


def _category_assignments(
    tasks: list[AgentTaskSpec],
    *,
    events_per_task: int,
    balance_change_types: bool,
) -> list[dict[str, Any]]:
    if not balance_change_types:
        return [
            {"task": task, "target_change_types": PAPER_CHANGE_TYPES[:events_per_task]}
            for task in tasks
        ]
    assignments = []
    for index, task in enumerate(tasks):
        targets = [
            PAPER_CHANGE_TYPES[(index * events_per_task + offset) % len(PAPER_CHANGE_TYPES)]
            for offset in range(events_per_task)
        ]
        assignments.append({"task": task, "target_change_types": targets})
    return assignments


def _count_targets(assignments: list[dict[str, Any]]) -> dict[str, int]:
    counts = {key: 0 for key in PAPER_CHANGE_TYPES}
    for item in assignments:
        for change_type in item["target_change_types"]:
            counts[change_type] = counts.get(change_type, 0) + 1
    return counts


def _count_valid_change_types(records: list[dict[str, Any]]) -> dict[str, int]:
    counts = {key: 0 for key in PAPER_CHANGE_TYPES}
    for record in records:
        change_type = str(record.get("change_type") or "")
        counts[change_type] = counts.get(change_type, 0) + 1
    return counts


def _path_contains(parent: Path, child: Path) -> bool:
    try:
        child.relative_to(parent)
        return True
    except ValueError:
        return False


def _successful_variants_for_config(
    rq1_payload: dict[str, Any],
    base_raw: dict[str, Any],
    rq1_base_dir: Path,
) -> list[dict[str, Any]]:
    task_dependencies = {
        item["task_id"]: item.get("compile_before", [])
        for item in base_raw.get("agent_tasks", [])
    }
    variants = []
    seen = set()
    extractor = TheoremBlockExtractor()
    for item in rq1_payload.get("variants", []):
        if item.get("verifier", {}).get("success") is not True:
            continue
        path = _resolve_existing_record_path(item["path"], rq1_base_dir)
        content = path.read_text()
        theorem = item.get("theorem_name")
        block = theorem_block(content, theorem, extractor)
        key = (item["task_id"], normalize_proof_block(block))
        if key in seen:
            continue
        seen.add(key)
        compile_before = (
            task_dependencies.get(item["task_id"])
            or base_raw.get("project", {}).get("compile_before", [])
        )
        variants.append(
            {
                "task_id": item["task_id"],
                "variant_id": item["variant_id"],
                "path": str(path),
                "theorem_name": item.get("theorem_name"),
                "source": item.get("source"),
                "compile_before": compile_before,
            }
        )
    return variants


def _resolve_existing_record_path(value: Any, base_dir: Path) -> Path:
    path = Path(str(value))
    if path.is_absolute():
        return path

    candidates = []
    for root in (base_dir, *base_dir.parents, Path.cwd()):
        candidate = (root / path).resolve()
        if candidate not in candidates:
            candidates.append(candidate)

    for candidate in candidates:
        if candidate.is_file():
            return candidate
    return candidates[0]


def _pre_repair_check(
    *,
    project: RocqProjectConfig,
    event_record: dict[str, Any],
    variants: list[dict[str, Any]],
    fallback_compile_before: list[Path],
) -> dict[str, Any]:
    if not event_record.get("statement") or not event_record.get("changed_task_path"):
        return {"checked": False, "reason": "event missing statement or changed_task_path"}
    if not variants:
        return {"checked": False, "reason": "no successful variants for task"}

    event = _event_for_precheck(event_record)
    applier = EventApplierFactory().create("replace_file")
    checked = 0
    failures = 0
    successes = 0
    details = []
    for variant in variants:
        variant_path = Path(str(variant["path"]))
        if not variant_path.is_file():
            continue
        dependencies = [
            Path(item)
            for item in (variant.get("compile_before") or fallback_compile_before)
        ]
        with _temporary_trial_dir(event_record["event_id"], str(variant["variant_id"])) as trial_dir:
            for dependency in dependencies:
                copy_coq_dependency(project.root, trial_dir, dependency)
            changed = applier.apply(variant_path.read_text(), event)
            target = trial_dir / "changed.v"
            target.write_text(changed)
            result = _verify_trial_file(
                project=project,
                trial_dir=trial_dir,
                target=target,
                dependencies=dependencies,
            )
        checked += 1
        if result.success is False:
            failures += 1
        elif result.success is True:
            successes += 1
        details.append(
            {
                "variant_id": variant["variant_id"],
                "success": result.success,
                "stderr": result.stderr,
            }
        )
    return {
        "checked": checked > 0,
        "checked_variants": checked,
        "failing_variants": failures,
        "passing_variants": successes,
        "details": details[:5],
    }


def _event_for_precheck(event_record: dict[str, Any]):
    from proofgauge_rocq.core.models import MaintenanceEventSpec

    return MaintenanceEventSpec.from_dict(
        {
            "event_id": event_record["event_id"],
            "task_id": event_record["task_id"],
            "description": event_record.get("description") or event_record["event_id"],
            "change_type": event_record["change_type"],
            "changed_symbols": event_record.get("changed_symbols", []),
            "edit": {
                "kind": "replace_file",
                "theorem_name": event_record["theorem_name"],
                "statement": event_record["statement"],
                "changed_task_path": event_record["changed_task_path"],
                "patch_path": event_record["patch_path"],
            },
        }
    )


class _temporary_trial_dir:
    def __init__(self, event_id: str, variant_id: str):
        import tempfile

        self._tempfile = tempfile
        self._context = None
        self._event_id = event_id
        self._variant_id = variant_id

    def __enter__(self) -> Path:
        self._context = self._tempfile.TemporaryDirectory(
            prefix=(
                "rocq_event_precheck_"
                f"{_safe_slug(self._event_id)}_{_safe_slug(self._variant_id)}_"
            )
        )
        return Path(self._context.__enter__())

    def __exit__(self, exc_type, exc, tb):
        if self._context is not None:
            return self._context.__exit__(exc_type, exc, tb)
        return None


def _verify_trial_file(
    *,
    project: RocqProjectConfig,
    trial_dir: Path,
    target: Path,
    dependencies: list[Path],
):
    trial_project = RocqProjectConfig(
        root=trial_dir,
        coqc_args=project.coqc_args,
        compile_before=dependencies,
        timeout_seconds=project.timeout_seconds,
    )
    verifier = RocqVerifier(trial_project)
    for dependency_result in verifier.compile_dependencies():
        if dependency_result.success is not True:
            return dependency_result
    return verifier.verify_relative(target.relative_to(trial_dir))


def _agent_config(base: AgentConfig, config: AgentEventGenerationConfig) -> AgentConfig:
    agent_type = config.agent_type or base.type
    return AgentConfig(
        type=agent_type,
        profile=base.profile,
        reasoning_effort=config.reasoning_effort or base.reasoning_effort or "high",
        model=config.model or (base.model if _agent_config_type(agent_type) == _agent_config_type(base.type) else None),
        sandbox=base.sandbox,
        approval="acceptEdits" if agent_type in {"claude", "claude_code"} else base.approval,
        timeout_seconds=(
            config.timeout_seconds
            if config.timeout_seconds is not None
            else base.timeout_seconds
        ),
    )


def _public_event_spec(record: dict[str, Any], base_dir: Path) -> dict[str, Any]:
    changed_task_path = _relative_or_absolute(Path(str(record["changed_task_path"])), base_dir)
    patch_path = _relative_or_absolute(Path(str(record["patch_path"])), base_dir)
    return {
        "event_id": record["event_id"],
        "task_id": record["task_id"],
        "description": record.get("description") or record.get("title") or record["event_id"],
        "change_type": record["change_type"],
        "changed_symbols": record.get("changed_symbols", []),
        "edit": {
            "kind": "replace_file",
            "theorem_name": record["theorem_name"],
            "statement": record["statement"],
            "changed_task_path": str(changed_task_path),
            "patch_path": str(patch_path),
        },
    }


def _event_generation_prompt(
    *,
    task: AgentTaskSpec,
    project: RocqProjectConfig,
    target_change_types: list[str],
) -> str:
    coqc_args = " ".join(project.coqc_args)
    events_per_task = len(target_change_types)
    target_lines = "\n".join(
        f"- event_{index + 1:02d}: {change_type}"
        for index, change_type in enumerate(target_change_types)
    )
    return f"""You are building realistic Coq proof-maintenance benchmark events.

Files in this workspace:
- task.v and base_task.v: the original Coq theorem-level task.
- EVENT_INSTRUCTIONS.md: exact artifact contract.
- No RQ1 proof variant is available. This is a variant-blind paper-quality run.

Create exactly {events_per_task} event directories under ./events for task {task.task_id}.
The target theorem is `{task.theorem_name}`.

This run uses a balanced paper quota. Generate exactly one event for each
assigned category below. Use the listed directory names exactly, and set each
event.json `change_type` exactly to that category:
{target_lines}

Each event must represent realistic Coq/program evolution, not a proof-style
cleanup.

For each event, produce event.json, changed_task.v, oracle_verified.v, and
patch.diff. changed_task.v should express the public post-event target shape;
use `Proof. Admitted.` only as a placeholder for the target theorem if needed.
oracle_verified.v must be a complete verified solution for the same event.

Run and fix each oracle until this command succeeds:
  opam exec --switch=coq-8.18 -- coqc {coqc_args} oracle_verified.v

Do not use Admitted/admit/Axiom/Parameter/Hypothesis/Variable/Abort in
oracle_verified.v. Keep events small to medium and semantically meaningful."""


def _event_generation_instructions(
    *,
    task: AgentTaskSpec,
    project: RocqProjectConfig,
    target_change_types: list[str],
) -> str:
    coqc_args = " ".join(project.coqc_args)
    categories = " | ".join(sorted(ALLOWED_CHANGE_TYPES))
    events_per_task = len(target_change_types)
    target_lines = "\n".join(
        f"{index + 1}. `{change_type}`"
        for index, change_type in enumerate(target_change_types)
    )
    return f"""# Coq Maintenance Event Generation Contract

Generate exactly {events_per_task} maintenance events for `{task.task_id}`.
The target theorem is `{task.theorem_name}`.

Balanced quota assignment for this task:

{target_lines}

Directory format:

```text
events/<event_id>/
  event.json
  changed_task.v
  oracle_verified.v
  patch.diff
```

Use these event directories and categories exactly:

{target_lines}

`event.json` must contain:

```json
{{
  "event_id": "{task.task_id}__event_01",
  "task_id": "{task.task_id}",
  "title": "short human-readable title",
  "intent": "user-facing maintenance request in one or two sentences",
  "change_type": "{categories}",
  "expected_behavior": "what should be true after the event",
  "changed_symbols": ["{task.theorem_name}"],
  "difficulty": "small | medium",
  "why_realistic": "why a Coq developer would plausibly make this change"
}}
```

Rules:

- Design from `base_task.v` and realistic Coq/program evolution, not from any
  particular proof variant.
- The event must change public specification, supported boundary cases,
  executable/spec behavior, or helper representation. Do not create proof-only
  cleanup.
- `changed_task.v` should express the public changed task and may contain
  `Proof. Admitted.` as a placeholder for the target theorem proof.
- `oracle_verified.v` must be a complete Coq file that verifies the same event.
- `patch.diff` should be a unified diff from `base_task.v` to `changed_task.v`.
- `oracle_verified.v` must not use Admitted/admit/Axiom/Parameter/Hypothesis/
  Variable/Abort or any other escape hatch.
- Verify each oracle with:
  `opam exec --switch=coq-8.18 -- coqc {coqc_args} oracle_verified.v`
"""


def _parallel_map(items, fn, *, max_workers: int):
    if max_workers <= 1:
        return [fn(item) for item in items]
    completed = []
    with ThreadPoolExecutor(max_workers=max_workers) as executor:
        futures = {executor.submit(fn, item): index for index, item in enumerate(items)}
        for future in as_completed(futures):
            completed.append((futures[future], future.result()))
    completed.sort(key=lambda item: item[0])
    return [item[1] for item in completed]


def _event_id_from_json(path: Path, *, fallback: str) -> str:
    try:
        data = json.loads(path.read_text())
    except json.JSONDecodeError:
        return fallback
    return str(data.get("event_id") or fallback)


def _statement_from_block(block: str) -> str:
    lines = []
    for line in block.splitlines():
        lines.append(line)
        if line.rstrip().endswith("."):
            break
    return "\n".join(lines).strip()


def _diff_stats(before: str, after: str) -> dict[str, int]:
    changed = [
        line
        for line in difflib.unified_diff(before.splitlines(), after.splitlines(), lineterm="")
        if (line.startswith("+") or line.startswith("-"))
        and not line.startswith("+++")
        and not line.startswith("---")
    ]
    return {
        "changed_lines": len(changed),
        "added_lines": sum(1 for line in changed if line.startswith("+")),
        "deleted_lines": sum(1 for line in changed if line.startswith("-")),
    }


def _looks_proof_only_diff(before: str, after: str) -> bool:
    changed_lines = []
    for line in difflib.unified_diff(before.splitlines(), after.splitlines(), lineterm=""):
        if line.startswith(("+++", "---", "@@")) or not line.startswith(("+", "-")):
            continue
        stripped = line[1:].strip()
        if stripped:
            changed_lines.append(stripped)
    if not changed_lines:
        return False
    proof_like = 0
    for line in changed_lines:
        if _is_proof_like_line(line):
            proof_like += 1
    return proof_like == len(changed_lines)


def _is_proof_like_line(line: str) -> bool:
    prefixes = (
        "Proof",
        "Qed",
        "Defined",
        "Admitted",
        "intros",
        "intro",
        "apply",
        "exact",
        "rewrite",
        "simpl",
        "auto",
        "eauto",
        "lia",
        "omega",
        "reflexivity",
        "destruct",
        "induction",
        "split",
        "-",
        "+",
        "*",
    )
    return line.startswith(prefixes) or line.startswith("{") or line.startswith("}")


def _new_escapes(base_text: str, candidate_text: str) -> list[str]:
    base = set(find_unsound_escapes(base_text))
    return [escape for escape in find_unsound_escapes(candidate_text) if escape not in base]


def _relative_or_absolute(path: Path, base_dir: Path) -> Path:
    try:
        return path.resolve().relative_to(base_dir.resolve())
    except ValueError:
        return path.resolve()


def _safe_slug(value: str) -> str:
    return "".join(ch if ch.isalnum() or ch in "._-" else "_" for ch in value)[:180]


def _completion_event_id(task_id: str, prefix: str, index: int) -> str:
    safe_prefix = _safe_slug(prefix).strip("_") or "completion"
    return f"{task_id}__{safe_prefix}_{index:02d}"


def _agent_prefix(config: AgentConfig) -> str:
    if config.type in {"claude", "claude_code"}:
        return "claude"
    if config.type in {"opencode", "open_code"}:
        return "opencode"
    return "codex"


def _agent_config_type(agent_type: str) -> str:
    if agent_type in {"claude", "claude_code"}:
        return "claude_code"
    if agent_type in {"opencode", "open_code"}:
        return "opencode"
    return "codex_cli"
