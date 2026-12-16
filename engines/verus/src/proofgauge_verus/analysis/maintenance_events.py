from __future__ import annotations

import csv
import difflib
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Protocol

from proofgauge.agent_retry import read_attempts, within_budget
from proofgauge.codex_runner import detect_codex_cli_version
from proofgauge_verus.agents.factory import AgentFactory
from proofgauge_verus.analysis.experiment_audit import (
    EventArtifactAuditor,
    ProofEscapeAuditor,
    RepairConsistencyAuditor,
)
from proofgauge_verus.analysis.maintainability_metrics import count_maintainability_metrics
from proofgauge_verus.analysis.verus_runner import VerusResult, VerusRunner
from proofgauge_verus.core.enums import AgentType
from proofgauge_verus.extractors.verification import VerificationExtractor
from proofgauge_verus.runner.prompts import PromptBuilder
from proofgauge_verus.runner.workspace import WorkspaceManager

DEFAULT_MAINTENANCE_EVENTS_OUTPUT = (
    "datasets/maintainability-rq/verusage-sampled-100-rq2-events"
)
DEFAULT_EVENT_REPAIR_OUTPUT = (
    "datasets/maintainability-rq/verusage-sampled-100-rq2-event-repair"
)

EVENT_REQUIRED_FIELDS = {
    "event_id",
    "task",
    "title",
    "intent",
    "change_type",
    "expected_behavior",
}
BANNED_ORACLE_MARKERS = (
    "assume(",
    "assume (",
    "admit()",
    "todo!()",
    "unimplemented!()",
    "assert(false)",
    "#[verifier::external_body]",
)
PAPER_CHANGE_TYPES = (
    "contract-evolution",
    "exec-behavior-evolution",
    "boundary-case-support",
    "representation-refactoring",
)
INCOMPLETE_AGENT_STREAM_MARKERS = (
    "Failed to authenticate",
    "API Error: 401",
)
PROOF_ONLY_PREFIXES = (
    "assert",
    "invariant",
    "decreases",
    "proof",
    "by",
    "//",
)


class EventVerusRunner(Protocol):
    def verify(self, task_path: str, timeout: int | None = None) -> VerusResult:
        ...


@dataclass(frozen=True)
class MaintenanceEvent:
    event_id: str
    task: str
    task_file: str
    title: str
    intent: str
    change_type: str
    difficulty: str | None
    event_dir: Path
    event_json_path: Path
    changed_task_path: Path
    oracle_path: Path
    patch_path: Path | None
    base_task_path: Path | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "event_id": self.event_id,
            "task": self.task,
            "task_file": self.task_file,
            "title": self.title,
            "intent": self.intent,
            "change_type": self.change_type,
            "difficulty": self.difficulty,
            "event_dir": str(self.event_dir),
            "event_json_path": str(self.event_json_path),
            "changed_task_path": str(self.changed_task_path),
            "oracle_path": str(self.oracle_path),
            "patch_path": str(self.patch_path) if self.patch_path else None,
            "base_task_path": str(self.base_task_path) if self.base_task_path else None,
        }


@dataclass(frozen=True)
class MaintenanceEventGenerationConfig:
    variants_path: Path
    dataset_dir: Path
    output_dir: Path
    events_per_task: int = 4
    agent_type: str = AgentType.CODEX_CLI.value
    model: str | None = None
    verus_path: str | None = None
    reasoning_effort: str | None = "high"
    task_timeout_seconds: int = 300
    verus_timeout_seconds: int = 90
    parallel: int = 1
    task_limit: int | None = None
    task_name: str | None = None
    task_names: set[str] | None = None
    expose_reference_variant: bool = False
    overwrite: bool = False
    target_complete_tasks: int | None = None
    completion_rounds: int = 1
    balance_change_types: bool = True


@dataclass(frozen=True)
class MaintenanceEventRepairConfig:
    pairs_dir: Path
    events_dir: Path
    output_dir: Path
    agent_type: str = AgentType.CODEX_CLI.value
    model: str | None = None
    reasoning_effort: str | None = "high"
    verus_path: str | None = None
    task_timeout_seconds: int = 300
    verus_timeout_seconds: int = 90
    parallel: int = 1
    pair_limit: int | None = None
    event_limit: int | None = None
    trial_limit: int | None = None
    expose_oracle: bool = False
    overwrite: bool = False


class MaintenanceEventRepository:
    def load_events(self, events_dir: Path) -> list[MaintenanceEvent]:
        root = events_dir / "events" if (events_dir / "events").is_dir() else events_dir
        events: list[MaintenanceEvent] = []
        for event_json in sorted(root.glob("*/event.json")):
            event_dir = event_json.parent
            data = _read_json(event_json)
            changed_task = event_dir / "changed_task.rs"
            oracle = event_dir / "oracle_verified.rs"
            base_task = event_dir / "base_task.rs"
            if not changed_task.is_file() or not oracle.is_file():
                continue
            task = str(data.get("task") or event_dir.name)
            event_id = str(data.get("event_id") or event_dir.name)
            events.append(
                MaintenanceEvent(
                    event_id=event_id,
                    task=task,
                    task_file=str(data.get("task_file") or f"{task}.rs"),
                    title=str(data.get("title") or event_id),
                    intent=str(data.get("intent") or ""),
                    change_type=str(data.get("change_type") or "unknown"),
                    difficulty=(
                        str(data["difficulty"])
                        if isinstance(data.get("difficulty"), str)
                        else None
                    ),
                    event_dir=event_dir,
                    event_json_path=event_json,
                    changed_task_path=changed_task,
                    oracle_path=oracle,
                    patch_path=(
                        event_dir / "patch.diff"
                        if (event_dir / "patch.diff").is_file()
                        else None
                    ),
                    base_task_path=base_task if base_task.is_file() else None,
                )
            )
        return events

    def load_by_task(self, events_dir: Path) -> dict[str, list[MaintenanceEvent]]:
        by_task: dict[str, list[MaintenanceEvent]] = {}
        for event in self.load_events(events_dir):
            keys = {event.task, Path(event.task_file).stem}
            for key in keys:
                by_task.setdefault(key, []).append(event)
        return by_task


class MaintenanceEventValidator:
    def __init__(
        self,
        verus_runner: EventVerusRunner,
        *,
        verus_timeout_seconds: int = 90,
        min_changed_lines: int = 1,
    ) -> None:
        self.verus_runner = verus_runner
        self.verus_timeout_seconds = verus_timeout_seconds
        self.min_changed_lines = min_changed_lines

    def validate_event(
        self,
        event_dir: Path,
        *,
        base_task_path: Path | None = None,
    ) -> dict[str, Any]:
        issues: list[str] = []
        event_json = event_dir / "event.json"
        changed_task = event_dir / "changed_task.rs"
        oracle = event_dir / "oracle_verified.rs"

        data: dict[str, Any] = {}
        if event_json.is_file():
            try:
                data = _read_json(event_json)
            except json.JSONDecodeError as exc:
                issues.append(f"event.json is not valid JSON: {exc}")
        else:
            issues.append("missing event.json")

        missing = sorted(EVENT_REQUIRED_FIELDS - set(data))
        if missing:
            issues.append(f"event.json missing required fields: {missing}")

        required_files = (
            (changed_task, "changed_task.rs"),
            (oracle, "oracle_verified.rs"),
        )
        for source_path, label in required_files:
            if not source_path.is_file():
                issues.append(f"missing {label}")
            elif not source_path.read_text(encoding="utf-8").strip():
                issues.append(f"{label} is empty")

        changed_diff = _diff_stats(
            base_task_path.read_text(encoding="utf-8")
            if base_task_path and base_task_path.is_file()
            else "",
            changed_task.read_text(encoding="utf-8") if changed_task.is_file() else "",
        )
        if base_task_path and base_task_path.is_file():
            if changed_diff["changed_lines"] < self.min_changed_lines:
                issues.append(
                    "changed_task.rs is too close to the base task to be a "
                    "meaningful maintenance event"
                )
            if _looks_proof_only_diff(base_task_path, changed_task):
                issues.append("event appears proof-only instead of user-visible")

        if isinstance(data.get("intent"), str) and len(data["intent"].strip()) < 30:
            issues.append("event intent is too short to audit")
        if str(data.get("change_type", "")).lower() in {"proof", "proof-only", "style"}:
            issues.append("event change_type is proof-only/style")

        oracle_text = oracle.read_text(encoding="utf-8") if oracle.is_file() else ""
        base_text = (
            base_task_path.read_text(encoding="utf-8")
            if base_task_path and base_task_path.is_file()
            else ""
        )
        for marker in _new_banned_markers(base_text, oracle_text):
            issues.append(f"oracle introduces banned marker: {marker}")

        changed_result = None
        if changed_task.is_file():
            changed_result = self.verus_runner.verify(
                str(changed_task),
                timeout=self.verus_timeout_seconds,
            ).to_dict()
            if changed_result.get("compilation_error"):
                issues.append("changed_task.rs has a Verus/Rust compilation error")

        oracle_result = None
        if oracle.is_file():
            oracle_result = self.verus_runner.verify(
                str(oracle),
                timeout=self.verus_timeout_seconds,
            ).to_dict()
            if not oracle_result.get("verified"):
                issues.append("oracle_verified.rs does not verify")

        event_audit = EventArtifactAuditor(
            min_changed_lines=self.min_changed_lines
        ).audit(
            event_json=data,
            base_task=base_text,
            changed_task=(
                changed_task.read_text(encoding="utf-8")
                if changed_task.is_file()
                else ""
            ),
            oracle_task=oracle_text,
            changed_verus=changed_result,
            oracle_verus=oracle_result,
        )
        _extend_unique(issues, event_audit.issues)

        event_id = str(data.get("event_id") or event_dir.name)
        return {
            "event_id": event_id,
            "task": data.get("task"),
            "event_dir": str(event_dir),
            "valid": not issues,
            "issues": issues,
            "changed_diff": changed_diff,
            "changed_verus": changed_result,
            "oracle_verus": oracle_result,
            "event_audit": event_audit.to_dict(),
            "normalized_change_type": event_audit.metrics.get("normalized_change_type"),
        }


class AgentMaintenanceEventGenerator:
    def __init__(self, project_root: Path) -> None:
        self.project_root = project_root

    def generate(self, config: MaintenanceEventGenerationConfig) -> dict[str, Any]:
        if config.output_dir.exists() and config.overwrite:
            shutil.rmtree(config.output_dir)
        config.output_dir.mkdir(parents=True, exist_ok=True)
        events_root = config.output_dir / "events"
        rejected_root = config.output_dir / "rejected"
        streams_root = config.output_dir / "streams"
        events_root.mkdir(parents=True, exist_ok=True)
        rejected_root.mkdir(parents=True, exist_ok=True)
        streams_root.mkdir(parents=True, exist_ok=True)

        selected = _select_event_generation_tasks(
            variants_path=config.variants_path,
            dataset_dir=config.dataset_dir,
            task_limit=config.task_limit,
            task_name=config.task_name,
            task_names=config.task_names,
        )
        if config.events_per_task <= 0:
            raise ValueError("events_per_task must be positive.")
        if not selected:
            raise ValueError(
                "No verified RQ1 variants matched base task files for event generation."
            )
        resolved_verus_path = VerusRunner(
            verus_path=config.verus_path,
            timeout=config.verus_timeout_seconds,
        ).find_verus(str(self.project_root))
        record_groups = _parallel_map_ordered(
            selected,
            lambda item: self._generate_for_item(
                item=item,
                config=config,
                resolved_verus_path=resolved_verus_path,
                events_root=events_root,
                rejected_root=rejected_root,
                streams_root=streams_root,
                target_change_types=_verus_target_change_types(
                    config.events_per_task, config.balance_change_types
                ),
            ),
            config.parallel,
        )
        records = [
            record
            for group in record_groups
            for record in group
        ]

        # Mirror Rocq Stage 2: run up to `completion_rounds` targeted slot-completion
        # passes for tasks missing any of the 4 balanced categories.
        if config.balance_change_types and config.events_per_task % len(PAPER_CHANGE_TYPES) == 0:
            per_type = config.events_per_task // len(PAPER_CHANGE_TYPES)
            item_by_task = {str(item["task"]): item for item in selected}
            for round_idx in range(1, max(0, config.completion_rounds) + 1):
                missing_jobs: list[tuple[dict[str, Any], list[str]]] = []
                complete_count = 0
                for item in selected:
                    t = str(item["task"])
                    counts: dict[str, int] = {ct: 0 for ct in PAPER_CHANGE_TYPES}
                    for rec in records:
                        if rec.get("task") == t and rec.get("valid"):
                            ct = str(rec.get("normalized_change_type") or "")
                            if ct in counts:
                                counts[ct] += 1
                    needed: list[str] = []
                    for ct in PAPER_CHANGE_TYPES:
                        deficit = max(0, per_type - counts[ct])
                        needed.extend([ct] * deficit)
                    if not needed:
                        complete_count += 1
                    else:
                        missing_jobs.append((item_by_task[t], needed))
                if config.target_complete_tasks and complete_count >= config.target_complete_tasks:
                    break
                if not missing_jobs:
                    break
                extra_groups = _parallel_map_ordered(
                    missing_jobs,
                    lambda pair_job: self._generate_for_item(
                        item=pair_job[0],
                        config=config,
                        resolved_verus_path=resolved_verus_path,
                        events_root=events_root,
                        rejected_root=rejected_root,
                        streams_root=streams_root,
                        target_change_types=pair_job[1],
                        event_id_prefix=f"completion_s{round_idx}",
                    ),
                    config.parallel,
                )
                for group in extra_groups:
                    records.extend(group)

        # Keep at most `per_type` valid events per (task, category) if balanced.
        if config.balance_change_types and config.events_per_task % len(PAPER_CHANGE_TYPES) == 0:
            per_type = config.events_per_task // len(PAPER_CHANGE_TYPES)
            kept_counts: dict[tuple[str, str], int] = {}
            for rec in records:
                if not rec.get("valid"):
                    continue
                t = str(rec.get("task") or "")
                ct = str(rec.get("normalized_change_type") or "")
                if ct not in PAPER_CHANGE_TYPES:
                    continue
                slot = (t, ct)
                if kept_counts.get(slot, 0) >= per_type:
                    rec["valid"] = False
                    rec.setdefault("issues", []).append("duplicate_category_slot")
                    ev_dir = Path(str(rec.get("event_dir") or ""))
                    if ev_dir.is_dir() and ev_dir.parent == events_root:
                        dest = rejected_root / ev_dir.name
                        if dest.exists():
                            shutil.rmtree(dest)
                        shutil.move(str(ev_dir), str(dest))
                        rec["event_dir"] = str(dest)
                else:
                    kept_counts[slot] = kept_counts.get(slot, 0) + 1

        summary = {
            "tasks": len(selected),
            "requested_events_per_task": config.events_per_task,
            "generated_events": len(records),
            "valid_events": sum(1 for record in records if record.get("valid")),
            "rejected_events": sum(1 for record in records if not record.get("valid")),
            "agent_type": config.agent_type,
            "model": config.model,
            "reasoning_effort": config.reasoning_effort,
            "task_timeout_seconds": config.task_timeout_seconds,
            "verus_path": resolved_verus_path,
            "parallel": max(1, config.parallel),
            "generation_mode": (
                "variant_exposed" if config.expose_reference_variant else "variant_blind"
            ),
        }
        manifest = {"summary": summary, "events": records}
        _write_json(config.output_dir / "manifest.json", manifest)
        _write_event_generation_csv(config.output_dir / "events.csv", records)
        return manifest

    def _generate_for_item(
        self,
        *,
        item: dict[str, Any],
        config: MaintenanceEventGenerationConfig,
        resolved_verus_path: str,
        events_root: Path,
        rejected_root: Path,
        streams_root: Path,
        target_change_types: list[str] | None = None,
        event_id_prefix: str | None = None,
    ) -> list[dict[str, Any]]:
        task = str(item["task"])
        ckpt_dir = streams_root.parent / "task_records"
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        ckpt_path = ckpt_dir / f"{_safe_slug(task)}__{event_id_prefix or 'init'}.json"
        if not config.overwrite and ckpt_path.is_file():
            return _read_json(ckpt_path)
        agent = AgentFactory.create(
            config.agent_type, model=config.model, reasoning_effort=config.reasoning_effort
        )
        verus_runner = VerusRunner(
            verus_path=resolved_verus_path,
            timeout=config.verus_timeout_seconds,
        )
        validator = MaintenanceEventValidator(
            verus_runner,
            verus_timeout_seconds=config.verus_timeout_seconds,
        )
        workspace_manager = WorkspaceManager(self.project_root)
        workspace = workspace_manager.create_workspace(
            _safe_slug(f"eventgen-{task}-{event_id_prefix or 'init'}"),
            "none",
            item["base_task_path"],
        )
        stream_stem = f"{_safe_slug(task)}__{event_id_prefix}" if event_id_prefix else _safe_slug(task)
        stream_path = streams_root / f"{stream_stem}{_stream_extension(agent)}"
        records: list[dict[str, Any]] = []
        requested_count = len(target_change_types) if target_change_types else config.events_per_task
        try:
            shutil.copy2(item["base_task_path"], workspace / "base_task.rs")
            if config.expose_reference_variant:
                shutil.copy2(
                    item["reference_variant_path"],
                    workspace / "reference_variant.rs",
                )
            (workspace / "events").mkdir(exist_ok=True)
            (workspace / "EVENT_INSTRUCTIONS.md").write_text(
                _event_generation_instructions(
                    task=task,
                    events_per_task=requested_count,
                    verus_path=resolved_verus_path,
                    expose_reference_variant=config.expose_reference_variant,
                    target_change_types=target_change_types,
                ),
                encoding="utf-8",
            )
            _stage_workspace(workspace, "maintenance event generation setup")

            start = time.monotonic()
            exit_code = agent.run(
                prompt=_event_generation_prompt(
                    task=task,
                    events_per_task=requested_count,
                    verus_path=resolved_verus_path,
                    expose_reference_variant=config.expose_reference_variant,
                    target_change_types=target_change_types,
                ),
                workdir=str(workspace),
                output_path=str(stream_path),
                timeout=config.task_timeout_seconds,
                extra_args=_verus_extra_args(resolved_verus_path),
            )
            attempts = read_attempts(stream_path)
            elapsed = sum(a["elapsed_seconds"] for a in attempts) if attempts else time.monotonic() - start

            generated = sorted((workspace / "events").glob("*/event.json"))
            variant_paths = [Path(p) for p in item.get("variant_paths", []) if Path(p).is_file()]
            for ev_index, generated_json in enumerate(generated):
                source_dir = generated_json.parent
                raw_event_id = _event_id_from_dir(source_dir)
                event_id = (
                    f"{task}__{event_id_prefix}_{ev_index + 1:02d}"
                    if event_id_prefix
                    else raw_event_id
                )
                target_dir = events_root / _safe_slug(f"{task}__{event_id}")
                if target_dir.exists():
                    shutil.rmtree(target_dir)
                shutil.copytree(source_dir, target_dir)
                shutil.copy2(item["base_task_path"], target_dir / "base_task.rs")
                if event_id_prefix and (target_dir / "event.json").is_file():
                    try:
                        ev_data = _read_json(target_dir / "event.json")
                        ev_data["event_id"] = event_id
                        _write_json(target_dir / "event.json", ev_data)
                    except json.JSONDecodeError:
                        pass

                validation = validator.validate_event(
                    target_dir,
                    base_task_path=Path(item["base_task_path"]),
                )
                if target_change_types:
                    norm_ct = str(validation.get("normalized_change_type") or "")
                    if norm_ct not in target_change_types:
                        validation["valid"] = False
                        validation["issues"].append(
                            f"change_type {norm_ct!r} not in requested quota {target_change_types}"
                        )
                # Mirror Rocq Stage 2 pre_repair_check: ensure the event actually
                # breaks at least one verified variant (reject trivial no-op events).
                if validation["valid"] and variant_paths and (target_dir / "changed_task.rs").is_file():
                    pre_check = _verus_event_pre_repair_check(
                        base_text=Path(item["base_task_path"]).read_text(encoding="utf-8"),
                        changed_text=(target_dir / "changed_task.rs").read_text(encoding="utf-8"),
                        variant_paths=variant_paths,
                        verus_runner=verus_runner,
                        timeout=config.verus_timeout_seconds,
                    )
                    validation["pre_repair_check"] = pre_check
                    if pre_check["failing_variants"] < 1:
                        validation["valid"] = False
                        validation["issues"].append(
                            "pre-repair check failed: no verified variant failed after event"
                        )
                if not validation["valid"]:
                    rejected_dir = rejected_root / target_dir.name
                    if rejected_dir.exists():
                        shutil.rmtree(rejected_dir)
                    shutil.move(str(target_dir), str(rejected_dir))
                    validation["event_dir"] = str(rejected_dir)

                records.append({
                    **validation,
                    "task": task,
                    "base_task_path": str(item["base_task_path"]),
                    "reference_variant_path": str(item["reference_variant_path"]),
                    "reference_variant_exposed": config.expose_reference_variant,
                    "agent_exit_code": exit_code,
                    "agent_elapsed_seconds": elapsed,
                    "agent_attempts": attempts,
                    "stream_path": str(stream_path),
                    "stream_bytes": _file_size(stream_path),
                })
            _write_json(ckpt_path, records)
            return records
        finally:
            workspace_manager.cleanup_workspace(workspace)


class MaintenanceEventRepairRunner:
    def __init__(self, project_root: Path) -> None:
        self.project_root = project_root

    def run(self, config: MaintenanceEventRepairConfig) -> dict[str, Any]:
        if config.output_dir.exists() and config.overwrite:
            shutil.rmtree(config.output_dir)
        config.output_dir.mkdir(parents=True, exist_ok=True)
        trials_root = config.output_dir / "trials"
        trials_root.mkdir(parents=True, exist_ok=True)

        pairs = [
            _resolve_pair_paths(pair, config.pairs_dir, self.project_root)
            for pair in _load_pairs(config.pairs_dir)
        ]
        if config.pair_limit is not None:
            pairs = pairs[: config.pair_limit]
        events_by_task = MaintenanceEventRepository().load_by_task(config.events_dir)
        resolved_verus_path = VerusRunner(
            verus_path=config.verus_path,
            timeout=config.verus_timeout_seconds,
        ).find_verus(str(self.project_root))

        all_jobs: list[tuple[dict[str, Any], MaintenanceEvent, str]] = []
        for pair in pairs:
            task_events = events_by_task.get(str(pair["task"]), [])
            selected_event_ids = pair.get("event_ids")
            if selected_event_ids:
                if isinstance(selected_event_ids, str):
                    wanted_event_ids = {selected_event_ids}
                else:
                    wanted_event_ids = {str(event_id) for event_id in selected_event_ids}
                task_events = [
                    event for event in task_events if event.event_id in wanted_event_ids
                ]
            if config.event_limit is not None:
                task_events = task_events[: config.event_limit]
            for event in task_events:
                for side in ("a", "b"):
                    if (
                        config.trial_limit is not None
                        and len(all_jobs) >= config.trial_limit
                    ):
                        break
                    all_jobs.append((pair, event, side))
                if (
                    config.trial_limit is not None
                    and len(all_jobs) >= config.trial_limit
                ):
                    break
            if config.trial_limit is not None and len(all_jobs) >= config.trial_limit:
                break

        completed_records: dict[str, dict[str, Any]] = {}
        jobs_to_run: list[tuple[dict[str, Any], MaintenanceEvent, str]] = []
        if not config.overwrite:
            for job in all_jobs:
                pair, event, side = job
                trial_id = self._trial_id(pair, event, side)
                existing = self._load_completed_trial_record(
                    pair=pair,
                    event=event,
                    side=side,
                    trials_root=trials_root,
                )
                if existing is not None:
                    result = existing["result"]
                    if result.get("agent_timeout_seconds") != config.task_timeout_seconds:
                        raise ValueError(f"{trial_id}: unknown or changed repair budget. Use a new output directory.")
                    completed_records[trial_id] = existing
                else:
                    jobs_to_run.append(job)
        else:
            jobs_to_run = all_jobs

        new_records = _parallel_map_ordered(
            jobs_to_run,
            lambda job: self._run_trial_job(
                job=job,
                trials_root=trials_root,
                resolved_verus_path=resolved_verus_path,
                config=config,
            ),
            config.parallel,
        )
        for record in new_records:
            completed_records[str(record["trial_id"])] = record

        records = [
            completed_records[self._trial_id(pair, event, side)]
            for pair, event, side in all_jobs
            if self._trial_id(pair, event, side) in completed_records
        ]

        summary = {
            "repair_attempts": len(records),
            "planned_trials": len(all_jobs),
            "executed_trials": len(new_records),
            "skipped_existing_trials": len(records) - len(new_records),
            "resume_enabled": not config.overwrite,
            "verified": sum(1 for item in records if item["result"].get("verified")),
            "verified_rate": (
                sum(1 for item in records if item["result"].get("verified"))
                / len(records)
                if records
                else 0
            ),
            "consistent_verified": sum(
                1 for item in records if _is_consistent_verified(item.get("result", {}))
            ),
            "consistent_verified_rate": (
                sum(
                    1
                    for item in records
                    if _is_consistent_verified(item.get("result", {}))
                )
                / len(records)
                if records
                else 0
            ),
            "pair_count": len({item["pair_id"] for item in records}),
            "event_count": len({item["event_id"] for item in records}),
            "agent_type": config.agent_type,
            "model": config.model,
            "reasoning_effort": config.reasoning_effort,
            "task_timeout_seconds": config.task_timeout_seconds,
            "expose_oracle": config.expose_oracle,
            "parallel": max(1, config.parallel),
        }
        payload = {"results": records, "summary": summary}
        _write_json(config.output_dir / "repair_results.json", payload)
        _write_event_repair_csv(config.output_dir / "repair_results.csv", records)
        return summary

    @staticmethod
    def _trial_id(pair: dict[str, Any], event: MaintenanceEvent, side: str) -> str:
        return _safe_slug(f"{pair['pair_id']}__{event.event_id}__variant_{side}")

    def _load_completed_trial_record(
        self,
        *,
        pair: dict[str, Any],
        event: MaintenanceEvent,
        side: str,
        trials_root: Path,
    ) -> dict[str, Any] | None:
        trial_id = self._trial_id(pair, event, side)
        trial_dir = trials_root / trial_id
        result_path = trial_dir / "result.json"
        if not result_path.is_file():
            return None

        record_path = trial_dir / "record.json"
        if record_path.is_file():
            record = _read_json(record_path)
            result = record.get("result")
            stream_path = Path(str(record.get("stream_path", "")))
            if isinstance(result, dict) and self._is_completed_repair_result(
                result,
                stream_path=stream_path if stream_path.is_file() else None,
            ):
                record["resumed_from_existing"] = True
                return record

        result = _read_json(result_path)
        if not isinstance(result, dict):
            return None
        stream_path = self._find_trial_stream_path(trial_dir)
        if not self._is_completed_repair_result(result, stream_path=stream_path):
            return None

        variant_path = Path(pair[f"variant_{side}_path"])
        return {
            "trial_id": trial_id,
            "pair_id": pair["pair_id"],
            "task": pair["task"],
            "event_id": event.event_id,
            "variant": side.upper(),
            "variant_path": str(variant_path),
            "event_dir": str(event.event_dir),
            "trial_dir": str(trial_dir),
            "stream_path": str(stream_path) if stream_path else "",
            "result": result,
            "resumed_from_existing": True,
        }

    @staticmethod
    def _find_trial_stream_path(trial_dir: Path) -> Path | None:
        for pattern in ("*.stream.jsonl", "*.jsonl", "*.txt"):
            matches = sorted(
                path
                for path in trial_dir.glob(pattern)
                if path.name not in {"result.json", "record.json"}
            )
            if matches:
                return matches[0]
        return None

    @staticmethod
    def _is_completed_repair_result(
        result: dict[str, Any],
        *,
        stream_path: Path | None,
    ) -> bool:
        if result.get("pre_repair_success") is True:
            return True
        if result.get("agent_attempts"):
            return True
        stream_bytes = int(result.get("stream_bytes") or 0)
        agent_ran = result.get("agent_ran")
        if agent_ran is False:
            return False
        if stream_path is not None and stream_path.is_file():
            stream_bytes = max(stream_bytes, _file_size(stream_path))
            stream_text = stream_path.read_text(encoding="utf-8", errors="ignore")
            if any(marker in stream_text for marker in INCOMPLETE_AGENT_STREAM_MARKERS):
                return False
        if agent_ran is None and stream_path is None and stream_bytes <= 0:
            return bool(
                result.get("verified")
                or result.get("timeout")
                or result.get("agent_success")
                or result.get("agent_exit_code") is not None
            )
        return stream_bytes > 0 or bool(result.get("verified")) or bool(result.get("timeout"))

    def _run_trial_job(
        self,
        *,
        job: tuple[dict[str, Any], MaintenanceEvent, str],
        trials_root: Path,
        resolved_verus_path: str,
        config: MaintenanceEventRepairConfig,
    ) -> dict[str, Any]:
        pair, event, side = job
        agent = AgentFactory.create(
            config.agent_type,
            model=config.model,
            reasoning_effort=config.reasoning_effort,
        )
        extractor = VerificationExtractor(
            VerusRunner(verus_path=resolved_verus_path, timeout=config.verus_timeout_seconds)
        )
        workspace_manager = WorkspaceManager(self.project_root)
        return self._run_trial(
            pair=pair,
            side=side,
            event=event,
            agent=agent,
            extractor=extractor,
            workspace_manager=workspace_manager,
            trials_root=trials_root,
            verus_path=resolved_verus_path,
            config=config,
        )

    def _run_trial(
        self,
        *,
        pair: dict[str, Any],
        side: str,
        event: MaintenanceEvent,
        agent: Any,
        extractor: VerificationExtractor,
        workspace_manager: WorkspaceManager,
        trials_root: Path,
        verus_path: str,
        config: MaintenanceEventRepairConfig,
    ) -> dict[str, Any]:
        variant_label = side.upper()
        variant_path = Path(pair[f"variant_{side}_path"])
        trial_id = self._trial_id(pair, event, side)
        trial_dir = trials_root / trial_id
        if trial_dir.exists():
            shutil.rmtree(trial_dir)
        trial_dir.mkdir(parents=True)

        workspace = workspace_manager.create_workspace(trial_id, "none", variant_path)
        stream_path = trial_dir / f"{trial_id}{_stream_extension(agent)}"
        input_variant = variant_path.read_text(encoding="utf-8")
        base_text = (
            event.base_task_path.read_text(encoding="utf-8")
            if event.base_task_path is not None and event.base_task_path.is_file()
            else ""
        )
        changed_text = (
            event.changed_task_path.read_text(encoding="utf-8")
            if event.changed_task_path.is_file()
            else ""
        )
        merge_applied, merged_variant = (
            _apply_verus_event_three_way(base_text, changed_text, input_variant)
            if base_text and changed_text
            else (False, input_variant)
        )
        try:
            shutil.copy2(event.event_json_path, workspace / "event.json")
            shutil.copy2(event.changed_task_path, workspace / "changed_task.rs")
            if config.expose_oracle:
                shutil.copy2(event.oracle_path, workspace / "oracle_verified.rs")
            if merge_applied:
                (workspace / "task.rs").write_text(merged_variant, encoding="utf-8")
                (trial_dir / "changed_variant.rs").write_text(merged_variant, encoding="utf-8")
            (workspace / "REPAIR_INSTRUCTIONS.md").write_text(
                _event_repair_instructions(
                    verus_path=verus_path,
                    expose_oracle=config.expose_oracle,
                    merge_applied=merge_applied,
                ),
                encoding="utf-8",
            )
            _stage_workspace(workspace, "maintenance event repair setup")

            pre_repair_success = False
            if merge_applied:
                pre_verus = VerusRunner(
                    verus_path=verus_path, timeout=config.verus_timeout_seconds
                ).verify(str(workspace / "task.rs"))
                if pre_verus.verified:
                    pre_audit = _audit_event_repair_consistency(
                        result={"verified": True},
                        event_json_path=event.event_json_path,
                        input_variant=input_variant,
                        final_content=merged_variant,
                        base_task_path=event.base_task_path,
                        changed_task=changed_text,
                    )
                    if pre_audit.get("passed"):
                        pre_repair_success = True

            if pre_repair_success:
                # Mirror Rocq Stage 3 short-circuit: proof survived event without repair.
                final_task = workspace / "task.rs"
                result = extractor.extract(
                    stream_path=str(stream_path),
                    task_path=str(final_task),
                    elapsed_seconds=0,
                    verus_path=verus_path,
                )
                result["total_time_seconds"] = 0.0
                result["total_input_tokens"] = 0
                result["cached_input_tokens"] = 0
                result["cache_write_input_tokens"] = 0
                result["total_output_tokens"] = 0
                result["reasoning_output_tokens"] = 0
                result["total_tokens"] = 0
                result["non_cached_tokens"] = 0
                result["total_turns"] = 0
                result["tool_calls"] = 0
                result["cost_usd"] = 0.0
                result["token_source"] = "pre_repair_survived"
                result["model"] = config.model or ""
                result["reasoning_effort"] = config.reasoning_effort or ""
                result["codex_cli_version"] = detect_codex_cli_version()
                result["pre_repair_success"] = True
                result["pre_repair_merge_applied"] = True
                final_content = merged_variant
                self._annotate_repair_result(
                    result=result,
                    input_variant=input_variant,
                    final_content=final_content,
                    changed_task_path=event.changed_task_path,
                    base_task_path=event.base_task_path,
                    event_json_path=event.event_json_path,
                    exit_code=0,
                    stream_path=stream_path,
                    elapsed=0.0,
                    timeout=config.task_timeout_seconds,
                    pre_repair_success=True,
                )
            else:
                start = time.monotonic()
                exit_code = agent.run(
                    prompt=_event_repair_prompt(
                        verus_path=verus_path,
                        expose_oracle=config.expose_oracle,
                        merge_applied=merge_applied,
                    ),
                    workdir=str(workspace),
                    output_path=str(stream_path),
                    timeout=config.task_timeout_seconds,
                    extra_args=_verus_extra_args(verus_path),
                )
                attempts = read_attempts(stream_path)
                elapsed = sum(a["elapsed_seconds"] for a in attempts) if attempts else time.monotonic() - start

                final_task = workspace / "task.rs"
                result = extractor.extract(
                    stream_path=str(stream_path),
                    task_path=str(final_task),
                    elapsed_seconds=elapsed,
                    verus_path=verus_path,
                )
                result.setdefault("model", config.model or "")
                result.setdefault("reasoning_effort", config.reasoning_effort or "")
                result.setdefault("codex_cli_version", detect_codex_cli_version())
                result["pre_repair_success"] = False
                result["pre_repair_merge_applied"] = merge_applied
                final_content = (
                    final_task.read_text(encoding="utf-8") if final_task.is_file() else ""
                )
                self._annotate_repair_result(
                    result=result,
                    input_variant=input_variant,
                    final_content=final_content,
                    changed_task_path=event.changed_task_path,
                    base_task_path=event.base_task_path,
                    event_json_path=event.event_json_path,
                    exit_code=exit_code,
                    stream_path=stream_path,
                    elapsed=elapsed,
                    timeout=config.task_timeout_seconds,
                    pre_repair_success=False,
                )

            (trial_dir / "input_variant.rs").write_text(input_variant, encoding="utf-8")
            if final_content:
                (trial_dir / "final.rs").write_text(final_content, encoding="utf-8")
            shutil.copy2(event.event_json_path, trial_dir / "event.json")
            shutil.copy2(event.changed_task_path, trial_dir / "changed_task.rs")
            _write_json(trial_dir / "result.json", result)

            record = {
                "trial_id": trial_id,
                "pair_id": pair["pair_id"],
                "task": pair["task"],
                "event_id": event.event_id,
                "variant": variant_label,
                "variant_path": str(variant_path),
                "event_dir": str(event.event_dir),
                "trial_dir": str(trial_dir),
                "stream_path": str(stream_path),
                "result": result,
            }
            _write_json(trial_dir / "record.json", record)
            return record
        finally:
            workspace_manager.cleanup_workspace(workspace)

    @staticmethod
    def _annotate_repair_result(
        *,
        result: dict[str, Any],
        input_variant: str,
        final_content: str,
        changed_task_path: Path,
        base_task_path: Path | None,
        event_json_path: Path,
        exit_code: int,
        stream_path: Path,
        elapsed: float,
        timeout: int,
        pre_repair_success: bool = False,
    ) -> None:
        diff = _diff_stats(input_variant, final_content)
        changed_task = (
            changed_task_path.read_text(encoding="utf-8")
            if changed_task_path.is_file()
            else ""
        )
        verifier = {
            "verified": result.get("verified"),
            "verification_time_ms": result.get("verification_time_ms"),
            "smt_time_ms": result.get("smt_time_ms"),
            "rlimit_count": result.get("rlimit_count"),
        }
        result["agent_timeout_seconds"] = timeout
        result["agent_elapsed_seconds"] = elapsed
        attempts = [] if pre_repair_success else read_attempts(stream_path)
        result["agent_attempts"] = attempts
        result["within_budget"] = (
            True if pre_repair_success else (exit_code != -1 and within_budget(attempts, elapsed, timeout))
        )
        result["timeout"] = bool(result.get("timeout") or not result["within_budget"])
        result["agent_exit_code"] = exit_code
        result["agent_ran"] = False if pre_repair_success else _file_size(stream_path) > 0
        result["stream_bytes"] = 0 if pre_repair_success else _file_size(stream_path)
        result["agent_success"] = bool(
            pre_repair_success or (exit_code == 0 and result["agent_ran"] and not result["timeout"])
        )
        result["code_changed"] = final_content != input_variant
        result["verified_after_change"] = bool(
            result.get("verified")
            and result["code_changed"]
            and (pre_repair_success or (exit_code == 0 and not result["timeout"]))
        )
        result["patch_added_lines"] = diff["added_lines"]
        result["patch_deleted_lines"] = diff["deleted_lines"]
        result["proof_diff_lines"] = diff["changed_lines"]
        result["changed_task_similarity"] = _similarity(final_content, changed_task)
        result["consistency_audit"] = _audit_event_repair_consistency(
            result=result,
            event_json_path=event_json_path,
            input_variant=input_variant,
            final_content=final_content,
            base_task_path=base_task_path,
            changed_task=changed_task,
        )
        result["maintainability_metrics"] = count_maintainability_metrics(
            final_content,
            verifier=verifier,
        )
        result["repair_effort_score"] = _repair_effort_score(result)


def _select_event_generation_tasks(
    *,
    variants_path: Path,
    dataset_dir: Path,
    task_limit: int | None,
    task_name: str | None,
    task_names: set[str] | None,
) -> list[dict[str, Any]]:
    payload = _read_json(variants_path)
    verified = [
        item
        for item in payload.get("variants", [])
        if item.get("verified") and Path(str(item.get("final_path", ""))).is_file()
    ]
    by_task: dict[str, list[dict[str, Any]]] = {}
    for item in verified:
        by_task.setdefault(str(item["task"]), []).append(item)

    selected: list[dict[str, Any]] = []
    normalized_task_names = (
        {name for task in task_names for name in {task, Path(task).stem}}
        if task_names
        else None
    )
    for task, variants in by_task.items():
        if task_name and task not in {task_name, Path(task_name).stem}:
            continue
        if normalized_task_names and task not in normalized_task_names:
            continue
        base_task_path = dataset_dir / f"{task}.rs"
        if not base_task_path.is_file():
            continue
        ordered_variants = sorted(variants, key=lambda item: str(item["variant_id"]))
        reference = ordered_variants[0]
        selected.append({
            "task": task,
            "base_task_path": base_task_path,
            "reference_variant_path": Path(reference["final_path"]),
            "variant_paths": [str(item["final_path"]) for item in ordered_variants],
        })
        if task_limit is not None and len(selected) >= task_limit:
            break
    return selected


def _verus_target_change_types(events_per_task: int, balance: bool) -> list[str] | None:
    if not balance:
        return None
    if events_per_task % len(PAPER_CHANGE_TYPES) == 0:
        reps = events_per_task // len(PAPER_CHANGE_TYPES)
        return [ct for ct in PAPER_CHANGE_TYPES for _ in range(reps)]
    return [PAPER_CHANGE_TYPES[i % len(PAPER_CHANGE_TYPES)] for i in range(events_per_task)]


def _apply_verus_event_three_way(
    base_task: str,
    changed_task: str,
    variant_text: str,
) -> tuple[bool, str]:
    """Deterministically apply (base_task -> changed_task) onto variant_text via 3-way merge."""
    with tempfile.TemporaryDirectory(prefix="pg_merge_") as tmpdir:
        tmp = Path(tmpdir)
        f_var = tmp / "variant.rs"
        f_base = tmp / "base.rs"
        f_chg = tmp / "changed.rs"
        f_var.write_text(variant_text, encoding="utf-8")
        f_base.write_text(base_task, encoding="utf-8")
        f_chg.write_text(changed_task, encoding="utf-8")
        proc = subprocess.run(
            ["git", "merge-file", "-p", str(f_var), str(f_base), str(f_chg)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout and "<<<<<<<" not in proc.stdout:
            return True, proc.stdout
    return False, variant_text


def _verus_event_pre_repair_check(
    *,
    base_text: str,
    changed_text: str,
    variant_paths: list[Path],
    verus_runner: VerusRunner,
    timeout: int,
) -> dict[str, Any]:
    passing = 0
    failing = 0
    merged_count = 0
    with tempfile.TemporaryDirectory(prefix="pg_precheck_") as tmpdir:
        tmp = Path(tmpdir)
        for idx, vpath in enumerate(variant_paths[:2]):
            variant_text = vpath.read_text(encoding="utf-8")
            ok_merge, merged = _apply_verus_event_three_way(base_text, changed_text, variant_text)
            if not ok_merge:
                # Merge conflict means the event overlaps variant proof lines -> requires repair.
                failing += 1
                continue
            merged_count += 1
            cand = tmp / f"v{idx}.rs"
            cand.write_text(merged, encoding="utf-8")
            vr = verus_runner.verify(str(cand), timeout=timeout)
            if vr.verified:
                passing += 1
            else:
                failing += 1
    return {
        "checked_variants": min(len(variant_paths), 2),
        "merged_variants": merged_count,
        "passing_variants": passing,
        "failing_variants": failing,
    }


def _event_generation_prompt(
    task: str,
    events_per_task: int,
    verus_path: str,
    *,
    expose_reference_variant: bool = False,
    target_change_types: list[str] | None = None,
) -> str:
    reference_line = (
        "- reference_variant.rs: one already-verified LLM proof for debugging only.\n"
        if expose_reference_variant
        else ""
    )
    reference_rule = (
        "reference_variant.rs is context only; do not tailor an event to make that "
        "particular proof easier or harder."
        if expose_reference_variant
        else (
            "This is a variant-blind paper-quality generation run: no RQ1 proof "
            "variant is available. Design events only from the original task's "
            "intended behavior and realistic program evolution."
        )
    )
    quota_block = ""
    if target_change_types:
        lines = "\n".join(
            f"  - event_{i + 1:02d}: change_type MUST be `{ct}`"
            for i, ct in enumerate(target_change_types)
        )
        quota_block = f"\nAssigned category quota (follow strictly):\n{lines}\n"
    return f"""You are building realistic Verus proof-maintenance benchmark events.

Use only files in the current workspace. Do not inspect parent directories,
source datasets, or hidden folders.

Files in this workspace:
- task.rs and base_task.rs: the original Verus task.
{reference_line}- No oracle solution is provided for repair agents; the oracle you create is
  only for offline event validation.
- EVENT_INSTRUCTIONS.md: exact artifact contract.

Create exactly {events_per_task} event directories under ./events for task {task}.
Each event must be a realistic verified-program evolution change, not a proof
style cleanup. Use the four paper categories: contract-evolution,
exec-behavior-evolution, boundary-case-support, or representation-refactoring.
{quota_block}For each event, produce event.json, changed_task.rs, oracle_verified.rs, and patch.diff.

{reference_rule}

Run `{verus_path} --output-json --error-format=json --time oracle_verified.rs`
for each oracle and fix it until it verifies. Do not introduce any NEW
`assume()`, `admit()`, `todo!()`, `unimplemented!()`, `assert(false)`, or
`#[verifier::external_body]` (preserve any pre-existing trusted stubs or
unimplemented helper declarations already present in `base_task.rs`).

Each event must genuinely alter or strengthen the verification obligation of the
target function(s) (not a trivially equivalent edit or an unrelated helper that
leaves existing proofs unaffected), while remaining small to medium so a future
agent can repair an existing proof variant within 300s.
"""


def _event_generation_instructions(
    *,
    task: str,
    events_per_task: int,
    verus_path: str,
    expose_reference_variant: bool = False,
    target_change_types: list[str] | None = None,
) -> str:
    reference_file_line = (
        "- `reference_variant.rs` may be present only in debug runs; do not use it "
        "to target a particular proof.\n"
        if expose_reference_variant
        else (
            "- This is variant-blind: no RQ1 proof variant is available during "
            "event generation.\n"
        )
    )
    quota_section = ""
    if target_change_types:
        rows = "\n".join(
            f"- `events/{task}__event_{i + 1:02d}/`: `change_type` = `\"{ct}\"`"
            for i, ct in enumerate(target_change_types)
        )
        quota_section = f"\nAssigned category slots:\n\n{rows}\n"
    return f"""# Maintenance Event Generation Contract

Generate exactly {events_per_task} maintenance events for `{task}`.
{quota_section}
Directory format:

```text
events/<event_id>/
  event.json
  changed_task.rs
  oracle_verified.rs
  patch.diff
```

`event.json` must contain:

```json
{{
  "event_id": "{task}__event_01",
  "task": "{task}",
  "task_file": "{task}.rs",
  "title": "short human-readable title",
  "intent": "user-facing maintenance request in one or two sentences",
  "change_type": "contract-evolution",
  "expected_behavior": "what should be true after the event",
  "affected_items": ["function or spec names"],
  "difficulty": "small | medium",
  "why_realistic": "why a user would plausibly request this change"
}}
```

Rules:

- The event must change user-visible behavior, public specification, supported
  input domain, executable structure, or helper spec representation. Do not
  create a proof-only cleanup.
- `changed_task.rs` should express the changed task and may fail verification
  because old proofs have not been repaired.
- `oracle_verified.rs` must be a complete verified solution for the same event.
- `patch.diff` should be a unified diff from `base_task.rs` to
  `changed_task.rs`.
- The event must be independent of the particular proof in
  any RQ1 variant. Design from the task and realistic program evolution, not
  from which proof variant looks easier to break.
{reference_file_line}- Do not introduce any NEW `assume()`, `admit()`, `todo!()`, `unimplemented!()`,
  `assert(false)`, or `#[verifier::external_body]` (preserve any pre-existing
  trusted stubs or helper declarations already present in `base_task.rs`).
- Make sure each event genuinely modifies or strengthens the verification
  obligation of the target function(s) so that existing proofs must engage with
  the change (avoid no-op refactors or unused helpers).
- Verify each oracle with:
  `{verus_path} --output-json --error-format=json --time oracle_verified.rs`
"""


def _event_repair_prompt(
    verus_path: str,
    *,
    expose_oracle: bool = False,
    merge_applied: bool = False,
) -> str:
    oracle_note = (
        "An oracle_verified.rs file is present only as a debugging/reference artifact."
        if expose_oracle
        else "No oracle solution is provided. Do not assume one exists."
    )
    if merge_applied:
        state_desc = (
            "`task.rs` already has the public maintenance event surface applied to "
            "an existing Verus proof variant, and currently fails verification. "
            "`event.json` describes the event intent and `changed_task.rs` shows the "
            "public post-event task shape (without an oracle proof)."
        )
        edit_rule = (
            "- Prefer editing only proof/ghost code in `task.rs` to repair the proof "
            "for the already-applied event surface."
        )
    else:
        state_desc = (
            "`task.rs` is an existing verified Verus proof variant before the "
            "maintenance event. `event.json` describes the requested user-visible "
            "change and `changed_task.rs` shows the intended post-event task shape "
            "(without an oracle proof)."
        )
        edit_rule = (
            "- Apply the public event changes from `event.json` / `changed_task.rs` "
            "to `task.rs` and repair the proof so `task.rs` verifies."
        )
    return f"""You are repairing a Verus proof after a public maintenance event.

Edit only `task.rs`.
Use only files in the current workspace. Do not inspect parent directories,
source datasets, hidden oracle folders, or any reference solution.

Context:
{state_desc}
{oracle_note}

Rules:
{edit_rule}
- Preserve the public post-event specification and executable behavior of the event.
- Preserve imports, definitions, and unrelated functions/specifications.
- Prefer a local proof repair over an unrelated rewrite when possible.
- Do not weaken any `requires`/`ensures` specification or bypass the event.
- Do not introduce any NEW `assume()`, `admit()`, `todo!()`, `unimplemented!()`, `assert(false)`, or `#[verifier::external_body]` (preserve any pre-existing stubs already present in the input file).
- Verify with:
  {verus_path} --output-json --error-format=json --time task.rs

Stop after `task.rs` verifies."""


def _event_repair_instructions(
    verus_path: str,
    *,
    expose_oracle: bool,
    merge_applied: bool = False,
) -> str:
    oracle_line = (
        "- oracle_verified.rs is present; use it only if this configuration permits.\n"
        if expose_oracle
        else "- oracle_verified.rs is intentionally absent in this trial.\n"
    )
    step1 = (
        "1. `task.rs` already includes the public event changes; inspect `event.json` and `changed_task.rs` for context."
        if merge_applied
        else "1. Apply the public event from `event.json` and `changed_task.rs` to `task.rs`."
    )
    return f"""# RQ2 Maintenance-Event Repair Trial

Files:

- task.rs: proof variant to repair.
- event.json: public maintenance event description.
- changed_task.rs: public post-event task shape (no oracle proof).
{oracle_line}
Goal:

{step1}
2. Repair proofs so `task.rs` verifies with:
   `{verus_path} --output-json --error-format=json --time task.rs`
3. Preserve behavior and specifications outside the event intent.
4. Do not weaken the event's changed specification.
5. Do not introduce any NEW `assume()`, `admit()`, `todo!()`, `unimplemented!()`, `assert(false)`, or `#[verifier::external_body]` (preserve any pre-existing stubs already present in the input file).
"""


def _diff_stats(before: str, after: str) -> dict[str, int]:
    added = 0
    deleted = 0
    for line in difflib.unified_diff(
        before.splitlines(),
        after.splitlines(),
        lineterm="",
    ):
        if line.startswith("+++") or line.startswith("---") or line.startswith("@@"):
            continue
        if line.startswith("+"):
            added += 1
        elif line.startswith("-"):
            deleted += 1
    return {
        "added_lines": added,
        "deleted_lines": deleted,
        "changed_lines": added + deleted,
    }


def _looks_proof_only_diff(base_task_path: Path, changed_task_path: Path) -> bool:
    if not base_task_path.is_file() or not changed_task_path.is_file():
        return False
    before = base_task_path.read_text(encoding="utf-8")
    after = changed_task_path.read_text(encoding="utf-8")
    changed_lines: list[str] = []
    for line in difflib.unified_diff(
        before.splitlines(),
        after.splitlines(),
        lineterm="",
    ):
        if line.startswith(("+++", "---", "@@")):
            continue
        if not line.startswith(("+", "-")):
            continue
        stripped = line[1:].strip()
        if stripped and _is_nontrivial_diff_line(stripped):
            changed_lines.append(stripped)
    if not changed_lines:
        return False
    proof_like = 0
    for line in changed_lines:
        if line.startswith(PROOF_ONLY_PREFIXES) or "assert(" in line:
            proof_like += 1
    return proof_like == len(changed_lines)


def _new_banned_markers(base_text: str, candidate_text: str) -> list[str]:
    _ = BANNED_ORACLE_MARKERS
    return ProofEscapeAuditor().new_escape_markers(base_text, candidate_text)


def _audit_event_repair_consistency(
    *,
    result: dict[str, Any],
    event_json_path: Path,
    input_variant: str,
    final_content: str,
    base_task_path: Path | None,
    changed_task: str,
) -> dict[str, Any]:
    event_data = _read_json(event_json_path) if event_json_path.is_file() else {}
    base_task = (
        base_task_path.read_text(encoding="utf-8")
        if base_task_path is not None and base_task_path.is_file()
        else ""
    )
    return RepairConsistencyAuditor().audit(
        result=result,
        event_json=event_data,
        input_variant=input_variant,
        final_content=final_content,
        base_task=base_task,
        changed_task=changed_task,
    ).to_dict()


def _is_consistent_verified(result: dict[str, Any]) -> bool:
    if not isinstance(result, dict) or not result.get("verified") or result.get("timeout"):
        return False
    if "within_budget" in result and (
        not result["within_budget"] or result.get("agent_exit_code") != 0
        or not result.get("verified_after_change")
    ):
        return False
    audit = result.get("consistency_audit")
    if not isinstance(audit, dict):
        return True
    return bool(audit.get("passed"))


def _is_nontrivial_diff_line(line: str) -> bool:
    return bool(line and line not in {"{", "}", "};", ");"})


def _repair_effort_score(result: dict[str, Any]) -> float | None:
    total_time = _number(result.get("total_time_seconds"))
    if total_time is None:
        return None
    turns = _number(result.get("total_turns")) or 0
    tokens = _number(result.get("total_tokens")) or 0
    patch = _number(result.get("proof_diff_lines")) or 0
    smt_time = _number(result.get("smt_time_ms")) or 0
    return total_time + 30.0 * turns + 0.0001 * tokens + 0.05 * patch + 0.001 * smt_time


def _similarity(left: str, right: str) -> float:
    if not left and not right:
        return 1.0
    if not left or not right:
        return 0.0
    return difflib.SequenceMatcher(None, left, right).ratio()


def _load_pairs(pairs_dir: Path) -> list[dict[str, Any]]:
    source = pairs_dir / "pairs.json"
    if source.is_file():
        return list(_read_json(source).get("pairs", []))
    return [
        _read_json(path)
        for path in sorted((pairs_dir / "pairs").glob("*/pair.json"))
    ]


def _resolve_pair_paths(
    pair: dict[str, Any],
    pairs_dir: Path,
    project_root: Path,
) -> dict[str, Any]:
    roots = _candidate_path_roots(pairs_dir, project_root)
    resolved = dict(pair)
    for key in (
        "variant_a_path",
        "variant_b_path",
        "variant_a_source_path",
        "variant_b_source_path",
    ):
        if key in resolved and resolved[key]:
            resolved[key] = str(_resolve_existing_path(resolved[key], roots))
    return resolved


def _candidate_path_roots(pairs_dir: Path, project_root: Path) -> list[Path]:
    roots: list[Path] = [Path.cwd(), project_root]
    roots.extend(project_root.parents)
    roots.append(pairs_dir)
    roots.extend(pairs_dir.parents)

    unique: list[Path] = []
    seen: set[Path] = set()
    for root in roots:
        try:
            resolved = root.resolve()
        except OSError:
            resolved = root
        if resolved not in seen:
            unique.append(resolved)
            seen.add(resolved)
    return unique


def _resolve_existing_path(value: Any, roots: list[Path]) -> Path:
    path = Path(str(value))
    if path.is_absolute():
        return path
    if path.exists():
        return path.resolve()
    for root in roots:
        candidate = root / path
        if candidate.exists():
            return candidate.resolve()
    return path


def _safe_slug(value: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_.-]+", "_", value).strip("_")
    if len(cleaned) <= 180:
        return cleaned or "event"
    digest = hashlib.sha1(cleaned.encode("utf-8")).hexdigest()[:10]
    return f"{cleaned[:169]}_{digest}"


def _event_id_from_dir(event_dir: Path) -> str:
    event_json = event_dir / "event.json"
    if not event_json.is_file():
        return event_dir.name
    try:
        data = _read_json(event_json)
    except json.JSONDecodeError:
        return event_dir.name
    return str(data.get("event_id") or event_dir.name)


def _stream_extension(agent: Any) -> str:
    return ".stream.jsonl" if agent.agent_type in {"claude-code", "opencode", "codex-cli", "agy-cli"} else ".stream.txt"


def _verus_extra_args(verus_path: str) -> dict[str, list[str]] | None:
    verus_dir = os.path.dirname(verus_path)
    return {"add_dirs": [verus_dir]} if verus_dir else None


def _stage_workspace(workspace: Path, message: str) -> None:
    git_env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "proofgauge-verus",
        "GIT_AUTHOR_EMAIL": "noreply@proofgauge-verus",
        "GIT_COMMITTER_NAME": "proofgauge-verus",
        "GIT_COMMITTER_EMAIL": "noreply@proofgauge-verus",
    }
    subprocess.run(
        ["git", "-C", str(workspace), "add", "-A"],
        capture_output=True,
        timeout=10,
        check=False,
    )
    subprocess.run(
        ["git", "-C", str(workspace), "commit", "-q", "-m", message, "--allow-empty"],
        capture_output=True,
        timeout=10,
        env=git_env,
        check=False,
    )


def _file_size(path: Path) -> int:
    return path.stat().st_size if path.is_file() else 0


def _number(value: Any) -> float | None:
    return float(value) if isinstance(value, int | float) else None


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _parallel_map_ordered(
    items: list[Any],
    worker: Any,
    parallel: int,
) -> list[Any]:
    workers = max(1, int(parallel or 1))
    if workers == 1 or len(items) <= 1:
        return [worker(item) for item in items]

    results: list[Any] = [None] * len(items)
    with ThreadPoolExecutor(max_workers=workers) as executor:
        future_to_index = {
            executor.submit(worker, item): index for index, item in enumerate(items)
        }
        for future in as_completed(future_to_index):
            results[future_to_index[future]] = future.result()
    return results


def _extend_unique(target: list[str], items: list[str]) -> None:
    for item in items:
        if item not in target:
            target.append(item)


def _write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2), encoding="utf-8")


def _write_event_generation_csv(path: Path, records: list[dict[str, Any]]) -> None:
    columns = [
        "event_id",
        "task",
        "valid",
        "issues",
        "changed_lines",
        "reference_variant_exposed",
        "agent_exit_code",
        "agent_elapsed_seconds",
        "stream_bytes",
    ]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for record in records:
            changed_diff = record.get("changed_diff", {})
            writer.writerow({
                "event_id": record.get("event_id"),
                "task": record.get("task"),
                "valid": record.get("valid"),
                "issues": "; ".join(record.get("issues", [])),
                "changed_lines": changed_diff.get("changed_lines"),
                "reference_variant_exposed": record.get("reference_variant_exposed"),
                "agent_exit_code": record.get("agent_exit_code"),
                "agent_elapsed_seconds": record.get("agent_elapsed_seconds"),
                "stream_bytes": record.get("stream_bytes"),
            })


def _write_event_repair_csv(path: Path, records: list[dict[str, Any]]) -> None:
    columns = [
        "trial_id",
        "pair_id",
        "task",
        "event_id",
        "variant",
        "verified",
        "consistent_verified",
        "consistency_issues",
        "event_delta_coverage",
        "event_removed_line_clearance",
        "surface_similarity",
        "total_time_seconds",
        "total_turns",
        "total_tokens",
        "cost_usd",
        "repair_effort_score",
        "proof_diff_lines",
        "patch_added_lines",
        "patch_deleted_lines",
        "verification_time_ms",
        "smt_time_ms",
        "rlimit_count",
        "stream_bytes",
    ]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for item in records:
            result = item.get("result", {})
            audit = result.get("consistency_audit", {}) if isinstance(result, dict) else {}
            writer.writerow({
                "trial_id": item.get("trial_id"),
                "pair_id": item.get("pair_id"),
                "task": item.get("task"),
                "event_id": item.get("event_id"),
                "variant": item.get("variant"),
                "verified": result.get("verified"),
                "consistent_verified": _is_consistent_verified(result),
                "consistency_issues": "; ".join(audit.get("issues", []))
                if isinstance(audit, dict)
                else "",
                "event_delta_coverage": audit.get("event_delta_coverage")
                if isinstance(audit, dict)
                else None,
                "event_removed_line_clearance": audit.get("event_removed_line_clearance")
                if isinstance(audit, dict)
                else None,
                "surface_similarity": audit.get("surface_similarity")
                if isinstance(audit, dict)
                else None,
                "total_time_seconds": result.get("total_time_seconds"),
                "total_turns": result.get("total_turns"),
                "total_tokens": result.get("total_tokens"),
                "cost_usd": result.get("cost_usd"),
                "repair_effort_score": result.get("repair_effort_score"),
                "proof_diff_lines": result.get("proof_diff_lines"),
                "patch_added_lines": result.get("patch_added_lines"),
                "patch_deleted_lines": result.get("patch_deleted_lines"),
                "verification_time_ms": result.get("verification_time_ms"),
                "smt_time_ms": result.get("smt_time_ms"),
                "rlimit_count": result.get("rlimit_count"),
                "stream_bytes": result.get("stream_bytes"),
            })
