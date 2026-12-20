from __future__ import annotations

import csv
import difflib
import json
import re
import shutil
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from proofgauge.agent_retry import within_budget
from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics
from proofgauge_rocq.analysis.safety import find_unsound_escapes, normalize_statement
from proofgauge_rocq.core.json_io import write_json
from proofgauge_rocq.core.models import MaintenanceEventSpec, PipelineConfig, RepairResult, VerificationRecord
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor
from proofgauge_rocq.pipelines.event_appliers import EventApplierFactory
from proofgauge_rocq.pipelines.repair_strategies import RepairCandidate, RepairStrategyFactory
from proofgauge_rocq.runners.verifier import RocqVerifier, copy_coq_dependency


class RQ2EventRepairPipeline:
    def __init__(
        self,
        config: PipelineConfig,
        *,
        event_applier_factory: EventApplierFactory | None = None,
        repair_factory: RepairStrategyFactory | None = None,
    ):
        self._config = config
        self._verifier = RocqVerifier(config.project)
        self._extractor = TheoremBlockExtractor()
        self._event_applier_factory = event_applier_factory or EventApplierFactory()
        self._repair_factory = repair_factory or RepairStrategyFactory(
            agent_config=config.agent,
            coqc_args=config.project.coqc_args,
        )

    def run(self, output_dir: Path, *, max_workers: int = 1) -> list[RepairResult]:
        output_dir.mkdir(parents=True, exist_ok=True)
        self._verifier.compile_dependencies()
        jobs = [
            (job_index, event, variant)
            for job_index, (event, variant) in enumerate(
                (event, variant)
                for event in self._config.events
                for variant in self._variants_for_event(event)
            )
        ]
        completed: list[tuple[int, RepairResult]] = []
        if max_workers <= 1:
            for job_index, event, variant in jobs:
                completed.append((job_index, self._run_trial(output_dir, event, variant)))
        else:
            with ThreadPoolExecutor(max_workers=max_workers) as executor:
                futures = {
                    executor.submit(self._run_trial, output_dir, event, variant): job_index
                    for job_index, event, variant in jobs
                }
                for future in as_completed(futures):
                    completed.append((futures[future], future.result()))
        completed.sort(key=lambda item: item[0])
        results = [item[1] for item in completed]
        payload = {
            "dataset_id": self._config.dataset_id,
            "max_workers": max_workers,
            "agent": {
                "type": self._config.agent.type,
                "model": self._config.agent.model,
                "reasoning_effort": self._config.agent.reasoning_effort,
                "timeout_seconds": self._config.agent.timeout_seconds,
            },
            "repairs": [result.to_dict() for result in results],
        }
        write_json(output_dir / "repair_results.json", payload)
        self._write_csv(output_dir / "repair_results.csv", results)
        self._write_report(output_dir / "repair_results.md", results)
        return results

    def _variants_for_event(self, event: MaintenanceEventSpec):
        return [variant for variant in self._config.variants if variant.task_id == event.task_id]

    def _run_trial(self, output_dir: Path, event: MaintenanceEventSpec, variant) -> RepairResult:
        trial_dir = output_dir / "trials" / f"{event.event_id}__{variant.variant_id}"
        trial_dir.mkdir(parents=True, exist_ok=True)
        changed_path = trial_dir / "changed.v"
        repaired_path = trial_dir / "repaired.v"

        original_content = variant.path.read_text()
        if _has_recoverable_repair_artifact(trial_dir, self._agent_prefix()):
            metadata_path = trial_dir / f"{self._agent_prefix()}_repair.run.json"
            metadata = _read_json_object(metadata_path) if metadata_path.is_file() else None
            if metadata and metadata.get("timeout_seconds") != self._config.agent.timeout_seconds:
                raise ValueError(f"{trial_dir}: repair budget changed. Use a new output directory.")
            return self._recover_existing_trial(
                trial_dir=trial_dir,
                changed_path=changed_path,
                repaired_path=repaired_path,
                original_content=original_content,
                event=event,
                variant=variant,
            )

        changed = self._apply_event(variant.path.read_text(), event)
        changed_path.write_text(changed)
        if event.edit.changed_task_path is not None:
            shutil.copy2(event.edit.changed_task_path, trial_dir / "changed_task.v")
        _write_public_event(trial_dir / "event.json", event)
        self._copy_compile_dependencies(trial_dir, variant)

        pre_repair = self._verify_trial_file(trial_dir, changed_path, variant)
        if _looks_like_environment_failure(pre_repair):
            return self._failed_environment_result(
                trial_dir=trial_dir,
                changed_path=changed_path,
                repaired_path=repaired_path,
                original_content=original_content,
                changed_content=changed,
                event=event,
                variant=variant,
                pre_repair=pre_repair,
            )

        if (
            pre_repair.success is True
            and _covers_public_file_event(changed, event)
            and not find_unsound_escapes(self._find_target_block(changed, event.edit.theorem_name))
        ):
            repaired_path.write_text(changed)
            write_json(trial_dir / "pre_repair_survived.json", {
                "pre_repair_success": True,
                "agent_ran": False,
                "timeout_seconds": self._config.agent.timeout_seconds,
            })
            return self._build_result(
                trial_dir=trial_dir,
                changed_path=changed_path,
                repaired_path=repaired_path,
                original_content=original_content,
                changed_content=changed,
                repaired_content=changed,
                event=event,
                variant=variant,
                pre_repair=pre_repair,
                post_repair=pre_repair,
                candidate_count=0,
                winning_candidate_index=-1,
                agent_metrics=_survived_agent_metrics(),
            )

        strategy = self._repair_factory.create(self._config.repair_strategy)
        candidates = strategy.generate(
            original_content=original_content,
            changed_content=changed,
            event=event,
            variant=variant,
            trial_dir=trial_dir,
        )
        post_repair, winning_candidate = self._verify_candidates(
            trial_dir=trial_dir,
            repaired_path=repaired_path,
            candidates=candidates,
            theorem_name=event.edit.theorem_name,
            expected_statement=event.edit.statement,
            event=event,
            variant=variant,
        )

        repaired_content = repaired_path.read_text() if repaired_path.is_file() else changed
        observed_candidate = winning_candidate or (candidates[0] if candidates else None)
        return self._build_result(
            trial_dir=trial_dir,
            changed_path=changed_path,
            repaired_path=repaired_path,
            original_content=original_content,
            changed_content=changed,
            repaired_content=repaired_content,
            event=event,
            variant=variant,
            pre_repair=pre_repair,
            post_repair=post_repair,
            candidate_count=len(candidates),
            winning_candidate_index=(
                candidates.index(winning_candidate) if winning_candidate else -1
            ),
            agent_metrics=(
                _agent_metrics(observed_candidate) if observed_candidate is not None
                else _agent_metrics_from_trial(trial_dir, self._agent_prefix())
            ),
        )

    def _build_result(
        self,
        *,
        trial_dir: Path,
        changed_path: Path,
        repaired_path: Path,
        original_content: str,
        changed_content: str,
        repaired_content: str,
        event: MaintenanceEventSpec,
        variant,
        pre_repair: VerificationRecord,
        post_repair: VerificationRecord,
        candidate_count: int,
        winning_candidate_index: int,
        agent_metrics: dict[str, int | float | bool | list[dict] | None],
    ) -> RepairResult:
        repair_metrics = _diff_metrics(original_content, repaired_content)
        event_metrics = _event_metrics(
            original_content=original_content,
            changed_content=changed_content,
            event=event,
        )
        repair_metrics.update(event_metrics)
        repair_metrics["pre_repair_failed"] = pre_repair.success is False
        repair_metrics["post_repair_success"] = post_repair.success is True
        repair_metrics["candidate_count"] = candidate_count
        repair_metrics["winning_candidate_index"] = winning_candidate_index
        repair_metrics["oracle_exposed"] = False
        repair_metrics["unsound_escape_count"] = len(
            find_unsound_escapes(self._find_target_block(repaired_content, event.edit.theorem_name))
        )
        repair_metrics.update(agent_metrics)
        budget = self._config.agent.timeout_seconds
        elapsed = agent_metrics.get("agent_elapsed_seconds")
        repair_metrics["agent_timeout_seconds"] = budget
        repair_metrics["agent_timed_out"] = agent_metrics.get("agent_exit_code") == -1
        repair_metrics["within_budget"] = not agent_metrics.get("agent_ran") or (
            within_budget(agent_metrics.get("agent_attempts", []), elapsed, budget)
            and not repair_metrics["agent_timed_out"]
        )
        repair_metrics["consistent_verified"] = (
            repair_metrics["post_repair_success"] is True
            and repair_metrics["unsound_escape_count"] == 0
            and repair_metrics["oracle_exposed"] is False
            and repair_metrics["within_budget"]
            and (not agent_metrics.get("agent_ran") or agent_metrics.get("agent_exit_code") == 0)
        )
        repair_metrics["repair_effort_score"] = _repair_effort_score(repair_metrics)
        final_metrics = count_rocq_metrics(repaired_content)

        return RepairResult(
            task_id=variant.task_id,
            event_id=event.event_id,
            variant_id=variant.variant_id,
            trial_dir=str(trial_dir),
            changed_path=str(changed_path),
            repaired_path=str(repaired_path),
            pre_repair=pre_repair,
            post_repair=post_repair,
            repair_metrics=repair_metrics,
            final_metrics=final_metrics,
        )

    def _recover_existing_trial(
        self,
        *,
        trial_dir: Path,
        changed_path: Path,
        repaired_path: Path,
        original_content: str,
        event: MaintenanceEventSpec,
        variant,
    ) -> RepairResult:
        changed_content = changed_path.read_text()
        repaired_content = repaired_path.read_text()
        survived_marker = trial_dir / "pre_repair_survived.json"
        if survived_marker.is_file():
            pre_repair = VerificationRecord(
                target=str(changed_path),
                success=True,
                elapsed_seconds=0.0,
                command=[],
                stderr="Recovered from survived pre-repair artifact.",
            )
            return self._build_result(
                trial_dir=trial_dir,
                changed_path=changed_path,
                repaired_path=repaired_path,
                original_content=original_content,
                changed_content=changed_content,
                repaired_content=repaired_content,
                event=event,
                variant=variant,
                pre_repair=pre_repair,
                post_repair=pre_repair,
                candidate_count=0,
                winning_candidate_index=-1,
                agent_metrics=_survived_agent_metrics(),
            )
        candidate_paths = sorted(trial_dir.glob("candidate_*.v"))
        winning_index = _first_verified_candidate_index(candidate_paths)
        pre_repair = VerificationRecord(
            target=str(changed_path),
            success=_compiled_artifact_exists(changed_path),
            elapsed_seconds=None,
            command=[],
            stderr="Recovered from existing trial artifact.",
        )
        post_repair = VerificationRecord(
            target=str(repaired_path),
            success=winning_index >= 0,
            elapsed_seconds=None,
            command=[],
            stderr="Recovered from existing trial artifact.",
        )
        return self._build_result(
            trial_dir=trial_dir,
            changed_path=changed_path,
            repaired_path=repaired_path,
            original_content=original_content,
            changed_content=changed_content,
            repaired_content=repaired_content,
            event=event,
            variant=variant,
            pre_repair=pre_repair,
            post_repair=post_repair,
            candidate_count=len(candidate_paths),
            winning_candidate_index=winning_index,
            agent_metrics=_agent_metrics_from_trial(trial_dir, self._agent_prefix()),
        )

    def _failed_environment_result(
        self,
        *,
        trial_dir: Path,
        changed_path: Path,
        repaired_path: Path,
        original_content: str,
        changed_content: str,
        event: MaintenanceEventSpec,
        variant,
        pre_repair: VerificationRecord,
    ) -> RepairResult:
        repaired_path.write_text(changed_content)
        post_repair = VerificationRecord(
            target=str(repaired_path),
            success=False,
            elapsed_seconds=None,
            command=[],
            stderr=pre_repair.stderr,
        )
        return self._build_result(
            trial_dir=trial_dir,
            changed_path=changed_path,
            repaired_path=repaired_path,
            original_content=original_content,
            changed_content=changed_content,
            repaired_content=changed_content,
            event=event,
            variant=variant,
            pre_repair=pre_repair,
            post_repair=post_repair,
            candidate_count=0,
            winning_candidate_index=-1,
            agent_metrics=_agent_metrics(None),
        )

    def _apply_event(self, content: str, event: MaintenanceEventSpec) -> str:
        return self._event_applier_factory.create(event.edit.kind).apply(content, event)

    def _verify_candidates(
        self,
        *,
        trial_dir: Path,
        repaired_path: Path,
        candidates: list[RepairCandidate],
        theorem_name: str,
        expected_statement: str,
        event: MaintenanceEventSpec,
        variant,
    ) -> tuple[VerificationRecord, RepairCandidate | None]:
        last_result: VerificationRecord | None = None
        for index, candidate in enumerate(candidates):
            candidate_path = trial_dir / f"candidate_{index:02d}_{candidate.candidate_id}.v"
            candidate_path.write_text(candidate.content)
            result = self._reject_or_verify_candidate(
                trial_dir=trial_dir,
                candidate_path=candidate_path,
                content=candidate.content,
                theorem_name=theorem_name,
                expected_statement=expected_statement,
                event=event,
                variant=variant,
            )
            last_result = result
            if result.success is True:
                shutil.copy2(candidate_path, repaired_path)
                return result, candidate
        if candidates:
            shutil.copy2(candidate_path, repaired_path)
        if last_result is None:
            repaired_path.write_text("")
            last_result = VerificationRecord(
                target=str(repaired_path),
                success=False,
                elapsed_seconds=None,
                command=[],
                stderr="No repair candidates generated",
            )
        return last_result, None

    def _reject_or_verify_candidate(
        self,
        *,
        trial_dir: Path,
        candidate_path: Path,
        content: str,
        theorem_name: str,
        expected_statement: str,
        event: MaintenanceEventSpec,
        variant,
    ) -> VerificationRecord:
        block = self._find_target_block(content, theorem_name)
        if normalize_statement(_statement_from_block(block)) != normalize_statement(expected_statement):
            return VerificationRecord(
                target=str(candidate_path),
                success=False,
                elapsed_seconds=None,
                command=[],
                stderr="Rejected repair candidate because it changed the public event statement.",
            )
        escapes = find_unsound_escapes(block)
        if escapes:
            return VerificationRecord(
                target=str(candidate_path),
                success=False,
                elapsed_seconds=None,
                command=[],
                stderr=(
                    "Rejected repair candidate because it contains disallowed "
                    "Coq escapes: "
                    + ", ".join(sorted(set(escapes)))
                ),
            )
        result = self._verify_trial_file(trial_dir, candidate_path, variant)
        if result.success is True and not _covers_public_file_event(content, event):
            return VerificationRecord(
                target=str(candidate_path),
                success=False,
                elapsed_seconds=result.elapsed_seconds,
                command=result.command,
                stderr=(
                    "Rejected repair candidate because it does not preserve "
                    "the public changed_task.v event surface."
                ),
            )
        return result

    def _find_target_block(self, content: str, theorem_name: str) -> str:
        try:
            return self._extractor.find(content, theorem_name).text
        except ValueError:
            return content

    def _copy_compile_dependencies(self, trial_dir: Path, variant=None) -> None:
        dependencies = (
            variant.compile_before
            if variant is not None and variant.compile_before is not None
            else self._config.project.compile_before
        )
        for dependency in dependencies:
            copy_coq_dependency(self._config.project.root, trial_dir, dependency)

    def _verify_trial_file(self, trial_dir: Path, path: Path, variant=None) -> VerificationRecord:
        project = self._config.project
        dependencies = (
            variant.compile_before
            if variant is not None and variant.compile_before is not None
            else project.compile_before
        )
        dependencies = [
            dependency
            for dependency in dependencies
            if (project.root / dependency).is_file()
            or (trial_dir / dependency).is_file()
        ]
        trial_project = type(project)(
            root=trial_dir,
            coqc_args=project.coqc_args,
            compile_before=dependencies,
            timeout_seconds=project.timeout_seconds,
        )
        verifier = RocqVerifier(trial_project)
        for dependency_result in verifier.compile_dependencies():
            if dependency_result.success is not True:
                return dependency_result
        return verifier.verify_relative(Path(path.name))

    def _agent_prefix(self) -> str:
        agent_type = self._config.agent.type
        if agent_type in {"agy", "agy_cli", "agy-cli"}:
            return "agy"
        if agent_type in {"claude", "claude_code"}:
            return "claude"
        if agent_type in {"opencode", "open_code"}:
            return "opencode"
        return "codex"

    def _write_csv(self, path: Path, results: list[RepairResult]) -> None:
        metric_names = sorted(results[0].repair_metrics.keys()) if results else []
        fieldnames = [
            "task_id",
            "event_id",
            "variant_id",
            "pre_repair_success",
            "post_repair_success",
            "post_repair_elapsed_seconds",
            *metric_names,
        ]
        with path.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=fieldnames)
            writer.writeheader()
            for result in results:
                row = {
                    "task_id": result.task_id,
                    "event_id": result.event_id,
                    "variant_id": result.variant_id,
                    "pre_repair_success": result.pre_repair.success,
                    "post_repair_success": result.post_repair.success,
                    "post_repair_elapsed_seconds": result.post_repair.elapsed_seconds,
                }
                row.update(result.repair_metrics)
                writer.writerow(row)

    def _write_report(self, path: Path, results: list[RepairResult]) -> None:
        lines = [
            "# Rocq RQ2 Event Repair\n",
            "\n",
            f"- dataset: `{self._config.dataset_id}`\n",
            f"- trials: {len(results)}\n",
            "\n",
            "| task | event | variant | pre | post | changed lines | hunks |\n",
            "|---|---|---|---:|---:|---:|---:|\n",
        ]
        for result in results:
            lines.append(
                "| {task} | {event} | {variant} | {pre} | {post} | {changed} | {hunks} |\n".format(
                    task=result.task_id,
                    event=result.event_id,
                    variant=result.variant_id,
                    pre=result.pre_repair.success,
                    post=result.post_repair.success,
                    changed=result.repair_metrics["changed_line_count"],
                    hunks=result.repair_metrics["hunk_count"],
                )
            )
        path.write_text("".join(lines))


def _diff_metrics(before: str, after: str) -> dict[str, int]:
    diff = list(
        difflib.unified_diff(
            before.splitlines(),
            after.splitlines(),
            lineterm="",
        )
    )
    changed = [
        line
        for line in diff
        if (line.startswith("+") or line.startswith("-"))
        and not line.startswith("+++")
        and not line.startswith("---")
    ]
    hunks = [line for line in diff if line.startswith("@@")]
    return {
        "changed_line_count": len(changed),
        "hunk_count": len(hunks),
        "added_line_count": sum(1 for line in changed if line.startswith("+")),
        "removed_line_count": sum(1 for line in changed if line.startswith("-")),
    }


def _statement_from_block(block: str) -> str:
    lines = []
    for line in block.splitlines():
        lines.append(line)
        if line.rstrip().endswith("."):
            break
    return "\n".join(lines)


def _event_metrics(
    *,
    original_content: str,
    changed_content: str,
    event: MaintenanceEventSpec,
) -> dict[str, int | float | None]:
    diff = _diff_metrics(original_content, changed_content)
    changed_symbols = event.changed_symbols
    covered = [
        symbol
        for symbol in changed_symbols
        if symbol and (symbol in event.edit.statement or symbol in changed_content)
    ]
    return {
        "event_delta_lines": diff["changed_line_count"],
        "event_hunk_count": diff["hunk_count"],
        "event_added_line_count": diff["added_line_count"],
        "event_removed_line_count": diff["removed_line_count"],
        "event_changed_symbol_count": len(changed_symbols),
        "event_delta_covered_symbols": len(covered),
        "event_delta_coverage": (
            len(covered) / len(changed_symbols) if changed_symbols else None
        ),
    }


def _survived_agent_metrics() -> dict[str, int | float | bool | list[dict] | str | None]:
    return {
        "agent_ran": False,
        "agent_exit_code": 0,
        "agent_elapsed_seconds": 0.0,
        "agent_attempts": [],
        "agent_tokens_used": 0,
        "total_input_tokens": 0,
        "cached_input_tokens": 0,
        "total_output_tokens": 0,
        "reasoning_output_tokens": 0,
        "non_cached_tokens": 0,
        "total_turns": 0,
        "tool_calls": 0,
        "token_source": "pre_repair_survived",
    }


def _agent_metrics(candidate: RepairCandidate | None) -> dict[str, int | float | bool | list[dict] | str | None]:
    if candidate is None:
        return {
            "agent_ran": False,
            "agent_exit_code": None,
            "agent_elapsed_seconds": None,
            "agent_tokens_used": None,
        }
    run = candidate.metadata.get("agent_run", {})
    if not run:
        return {
            "agent_ran": False,
            "agent_exit_code": None,
            "agent_elapsed_seconds": None,
            "agent_tokens_used": None,
        }
    return {
        "agent_ran": True,
        "agent_exit_code": run.get("exit_code"),
        "agent_elapsed_seconds": run.get("elapsed_seconds"),
        "agent_attempts": run.get("attempts", []),
        "agent_tokens_used": run.get("tokens_used"),
        "total_input_tokens": run.get("total_input_tokens"),
        "cached_input_tokens": run.get("cached_input_tokens"),
        "total_output_tokens": run.get("total_output_tokens"),
        "reasoning_output_tokens": run.get("reasoning_output_tokens"),
        "non_cached_tokens": run.get("non_cached_tokens"),
        "total_turns": run.get("total_turns"),
        "tool_calls": run.get("tool_calls"),
        "model": run.get("model"),
        "reasoning_effort": run.get("reasoning_effort"),
        "codex_cli_version": run.get("codex_cli_version"),
        "session_id": run.get("session_id"),
        "token_source": run.get("token_source"),
    }


def _agent_metrics_from_trial(
    trial_dir: Path,
    agent_prefix: str,
) -> dict[str, int | float | bool | list[dict] | str | None]:
    metadata = trial_dir / f"{agent_prefix}_repair.run.json"
    if metadata.is_file():
        run = _read_json_object(metadata)
        if not run:
            raise ValueError(f"Invalid recorded repair metadata: {metadata}")
        return {
            "agent_ran": True,
            "agent_exit_code": run["exit_code"],
            "agent_elapsed_seconds": run["elapsed_seconds"],
            "agent_attempts": run.get("attempts", []),
            "agent_tokens_used": run.get("tokens_used"),
            "total_input_tokens": run.get("total_input_tokens"),
            "cached_input_tokens": run.get("cached_input_tokens"),
            "total_output_tokens": run.get("total_output_tokens"),
            "reasoning_output_tokens": run.get("reasoning_output_tokens"),
            "non_cached_tokens": run.get("non_cached_tokens"),
            "total_turns": run.get("total_turns"),
            "tool_calls": run.get("tool_calls"),
            "model": run.get("model"),
            "reasoning_effort": run.get("reasoning_effort"),
            "codex_cli_version": run.get("codex_cli_version"),
            "session_id": run.get("session_id"),
            "token_source": run.get("token_source"),
        }
    stream_path = trial_dir / f"{agent_prefix}_repair.stream.jsonl"
    if not stream_path.is_file():
        stream_path = trial_dir / f"{agent_prefix}_repair.stream.txt"
    stderr_path = trial_dir / f"{agent_prefix}_repair.stream.stderr.txt"
    if not stream_path.is_file():
        return _agent_metrics(None)

    payload = _read_json_object(stream_path)
    stderr = stderr_path.read_text(errors="ignore") if stderr_path.is_file() else ""
    timed_out = "Timed out after" in stderr
    exit_code = -1 if timed_out else 0
    elapsed = None
    tokens = None
    if payload:
        if payload.get("is_error") is True:
            exit_code = 1
        duration_ms = payload.get("duration_ms")
        if isinstance(duration_ms, (int, float)):
            elapsed = duration_ms / 1000
        tokens = _tokens_used(payload)
    return {
        "agent_ran": True,
        "agent_exit_code": exit_code,
        "agent_elapsed_seconds": elapsed,
        "agent_tokens_used": tokens,
    }


def _has_recoverable_repair_artifact(trial_dir: Path, agent_prefix: str) -> bool:
    changed_path = trial_dir / "changed.v"
    repaired_path = trial_dir / "repaired.v"
    if not (changed_path.is_file() and repaired_path.is_file()):
        return False
    if (trial_dir / "pre_repair_survived.json").is_file():
        return True
    if (trial_dir / f"{agent_prefix}_repair.run.json").is_file():
        return True
    if any(trial_dir.glob("candidate_*.v")):
        return True
    return any(
        (trial_dir / name).is_file()
        for name in (
            f"{agent_prefix}_repair.last.txt",
            f"{agent_prefix}_repair.stream.jsonl",
            f"{agent_prefix}_repair.stream.txt",
            f"{agent_prefix}_repair.stream.stderr.txt",
        )
    )


def _read_json_object(path: Path) -> dict | None:
    try:
        payload = json.loads(path.read_text(errors="ignore"))
    except json.JSONDecodeError:
        return None
    return payload if isinstance(payload, dict) else None


def _tokens_used(payload: dict) -> int | None:
    usage = payload.get("usage")
    if not isinstance(usage, dict):
        return None
    total = 0
    found = False
    for key in (
        "input_tokens",
        "cache_creation_input_tokens",
        "cache_read_input_tokens",
        "output_tokens",
    ):
        value = usage.get(key)
        if isinstance(value, int):
            total += value
            found = True
    return total if found else None


def _first_verified_candidate_index(candidate_paths: list[Path]) -> int:
    for index, candidate_path in enumerate(candidate_paths):
        if _compiled_artifact_exists(candidate_path):
            return index
    return -1


def _compiled_artifact_exists(path: Path) -> bool:
    return any(path.with_suffix(suffix).is_file() for suffix in (".vo", ".vos", ".vok"))


def _looks_like_environment_failure(record: VerificationRecord) -> bool:
    stderr = record.stderr.lower()
    return any(
        needle in stderr
        for needle in (
            "cannot find a physical path bound to logical path",
            "unable to locate library",
            "no such file or directory",
            "can't find file",
        )
    )


def _repair_effort_score(metrics: dict[str, int | float | bool | list[dict] | None]) -> float:
    elapsed = metrics.get("agent_elapsed_seconds")
    tokens = metrics.get("agent_tokens_used")
    elapsed_score = elapsed if isinstance(elapsed, (int, float)) else 0
    token_score = 0.001 * tokens if isinstance(tokens, int) else 0
    return float(
        metrics["changed_line_count"]
        + 5 * metrics["hunk_count"]
        + 0.1 * elapsed_score
        + token_score
    )


def _write_public_event(path: Path, event: MaintenanceEventSpec) -> None:
    payload = {
        "event_id": event.event_id,
        "task_id": event.task_id,
        "description": event.description,
        "change_type": event.change_type,
        "changed_symbols": event.changed_symbols,
        "edit": {
            "kind": event.edit.kind,
            "theorem_name": event.edit.theorem_name,
            "statement": event.edit.statement,
            "changed_task_path": (
                str(event.edit.changed_task_path) if event.edit.changed_task_path else None
            ),
            "patch_path": str(event.edit.patch_path) if event.edit.patch_path else None,
        },
    }
    write_json(path, payload)


_REQUIRE_IMPORT_RE = re.compile(
    r"^(?:From\s+(?P<pkg>\S+)\s+)?Require\s+(?P<mode>Import|Export)?\s*(?P<mods>[^.]+)\.$"
)


def _parse_require_atoms(line: str) -> set[tuple[str, str]] | None:
    match = _REQUIRE_IMPORT_RE.match(line.strip())
    if not match:
        return None
    pkg = (match.group("pkg") or "").strip()
    mods = [tok for tok in match.group("mods").split() if tok]
    if not mods:
        return None
    return {(pkg, mod) for mod in mods}


def _covers_public_file_event(content: str, event: MaintenanceEventSpec) -> bool:
    if event.edit.kind != "replace_file" or event.edit.changed_task_path is None:
        return True
    target_surface = _public_surface_lines(
        event.edit.changed_task_path.read_text(),
        event.edit.theorem_name,
    )
    candidate_lines = _public_surface_lines(content, event.edit.theorem_name)
    candidate_surface = set(candidate_lines)
    candidate_imports: set[tuple[str, str]] = set()
    for line in candidate_lines:
        atoms = _parse_require_atoms(line)
        if atoms:
            candidate_imports.update(atoms)

    for line in target_surface:
        if line in candidate_surface:
            continue
        atoms = _parse_require_atoms(line)
        if atoms and atoms.issubset(candidate_imports):
            continue
        return False
    return True


def _public_surface_lines(content: str, theorem_name: str) -> list[str]:
    extractor = TheoremBlockExtractor()
    try:
        block = extractor.find(content, theorem_name)
    except ValueError:
        return _semantic_lines(content)
    lines = content.splitlines()
    start = block.start_line - 1
    end = block.end_line - 1
    block_lines = lines[start : end + 1]
    proof_start = len(block_lines)
    for index, line in enumerate(block_lines):
        if line.strip().startswith("Proof"):
            proof_start = index
            break
    surface = [*lines[:start], *block_lines[:proof_start], *lines[end + 1 :]]
    return _semantic_lines("\n".join(surface))


def _semantic_lines(content: str) -> list[str]:
    ignored_prefixes = ("(*", "*)")
    result = []
    for raw_line in content.splitlines():
        line = " ".join(raw_line.strip().split())
        if not line or line.startswith(ignored_prefixes):
            continue
        result.append(line)
    return result
