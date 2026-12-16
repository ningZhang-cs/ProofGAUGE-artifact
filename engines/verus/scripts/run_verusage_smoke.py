#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import re
import shutil
from pathlib import Path
from typing import Any

from proofgauge_verus.analysis.maintainability_rq import (
    HeuristicPreferenceJudge,
    PairBuildConfig,
    RQ1RunConfig,
    RQ1SampleRunner,
    RQ1VariantCollector,
    RQ2CorrelationAnalyzer,
    RQ2JudgeRunner,
    RQ2PairBuilder,
    RQ2StabilityRunner,
)
from proofgauge_verus.analysis.maintenance_events import (
    AgentMaintenanceEventGenerator,
    MaintenanceEventGenerationConfig,
    MaintenanceEventRepairConfig,
    MaintenanceEventRepairRunner,
)
from proofgauge_verus.analysis.verus_runner import VerusRunner


DEFAULT_TASKS = [
    "024__IR__IR__marshal_v__impl3__serialize.rs",
    "042__MA__MA__commit_mask__impl__set.rs",
]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-dataset", default="benchmarks/verusage-maintainability-sampled-100")
    parser.add_argument("--smoke-dataset", default="benchmarks/verusage-smoke-3")
    parser.add_argument("--output-dir", default="datasets/maintainability-rq/verusage-smoke-rq")
    parser.add_argument("--samples", type=int, default=2)
    parser.add_argument("--parallel", type=int, default=1)
    parser.add_argument("--task-timeout", type=int, default=300)
    parser.add_argument("--event-timeout", type=int, default=300)
    parser.add_argument("--repair-timeout", type=int, default=300)
    parser.add_argument("--verus-timeout", type=int, default=90)
    parser.add_argument("--agent", default="codex-cli", choices=["codex-cli", "opencode", "claude-code"])
    parser.add_argument("--model")
    parser.add_argument("--reasoning-effort", choices=["low", "medium", "high", "xhigh"], default="high")
    parser.add_argument("--output-model-label")
    parser.add_argument("--force", action=argparse.BooleanOptionalAction, default=True)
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

    project_root = _project_root()
    source_dataset = project_root / args.source_dataset
    smoke_dataset = project_root / args.smoke_dataset
    output_root = project_root / args.output_dir
    run_slug = _safe_slug(output_root.name)
    rq1_dir = output_root / f"{run_slug}-rq1"
    pairs_dir = output_root / "rq2-pairs"
    judge_dir = output_root / "rq2-judge"
    stability_dir = output_root / "rq2-stability"
    events_dir = output_root / "rq2-events"
    repair_dir = output_root / "rq2-event-repair"
    analysis_dir = output_root / "rq2-analysis"

    _prepare_smoke_dataset(source_dataset, smoke_dataset)
    output_root.mkdir(parents=True, exist_ok=True)

    print(f"[smoke] dataset: {_display_path(smoke_dataset, project_root)}")
    print(f"[smoke] output:  {_display_path(output_root, project_root)}")

    rq1_manifest = RQ1SampleRunner(project_root).run(
        RQ1RunConfig(
            dataset_dir=smoke_dataset,
            output_dir=rq1_dir,
            samples=args.samples,
            agent_type=args.agent,
            model=args.model,
            reasoning_effort=args.reasoning_effort,
            output_model_label=args.output_model_label,
            task_timeout_seconds=args.task_timeout,
            verus_timeout_seconds=args.verus_timeout,
            parallel=args.parallel,
            verus_path=None,
            force=args.force,
        )
    )
    rq1_payload = RQ1VariantCollector().collect(
        [Path(path) for path in rq1_manifest.get("result_dirs", [])],
        rq1_dir,
    )
    rq1_summary = rq1_payload["summary"]
    print(f"[smoke] rq1 verified variants: {rq1_summary.get('verified_variants')}")
    print(
        "[smoke] rq1 tasks with >=2 verified variants: "
        f"{rq1_summary.get('tasks_with_two_or_more_verified_variants')}"
    )

    pair_manifest = RQ2PairBuilder().build(
        PairBuildConfig(
            variants_path=rq1_dir / "variants.json",
            output_dir=pairs_dir,
            max_pairs_per_task=1,
        )
    )
    print(f"[smoke] rq2 pairs: {pair_manifest.get('pair_count')}")

    judge_summary = RQ2JudgeRunner().run(
        pairs_dir,
        judge_dir,
        HeuristicPreferenceJudge(),
        limit=1,
        parallel=1,
    )
    verus_runner = VerusRunner(timeout=args.verus_timeout)
    verus_runner.find_verus(str(project_root))
    stability_summary = RQ2StabilityRunner(verus_runner).run(
        pairs_dir,
        stability_dir,
        repeats=1,
        timeout=args.verus_timeout,
        limit=1,
        parallel=1,
    )

    events_payload: dict[str, Any] = {"summary": {"valid_events": 0}, "events": []}
    repair_summary: dict[str, Any] = {
        "repair_attempts": 0,
        "verified": 0,
        "consistent_verified": 0,
    }
    repair_health: dict[str, Any] = {
        "verified_escape_clean": 0,
        "consistency_audit_passed": 0,
    }
    repair_path: Path | None = None
    event_task_names = _first_pair_task_names(pair_manifest, limit=1)
    if event_task_names:
        events_payload = AgentMaintenanceEventGenerator(project_root).generate(
            MaintenanceEventGenerationConfig(
                variants_path=rq1_dir / "variants.json",
                dataset_dir=smoke_dataset,
                output_dir=events_dir,
                events_per_task=1,
                agent_type=args.agent,
                model=args.model,
                reasoning_effort=args.reasoning_effort,
                task_timeout_seconds=args.event_timeout,
                verus_timeout_seconds=args.verus_timeout,
                parallel=1,
                task_names=event_task_names,
                expose_reference_variant=False,
                overwrite=True,
            )
        )
        repair_summary = MaintenanceEventRepairRunner(project_root).run(
            MaintenanceEventRepairConfig(
                pairs_dir=pairs_dir,
                events_dir=events_dir,
                output_dir=repair_dir,
                agent_type=args.agent,
                model=args.model,
                reasoning_effort=args.reasoning_effort,
                task_timeout_seconds=args.repair_timeout,
                verus_timeout_seconds=args.verus_timeout,
                parallel=1,
                pair_limit=1,
                event_limit=1,
                trial_limit=2,
                expose_oracle=False,
                overwrite=True,
            )
        )
        repair_path = repair_dir / "repair_results.json"
        repair_health = _repair_health(repair_path)

    analysis = RQ2CorrelationAnalyzer().analyze(
        pairs_dir,
        analysis_dir,
        judgments_path=judge_dir / "judgments.json",
        stability_path=stability_dir / "stability.json",
        repair_path=repair_path,
    )

    summary = {
        "dataset": _display_path(smoke_dataset, project_root),
        "output_dir": _display_path(output_root, project_root),
        "tasks": DEFAULT_TASKS,
        "rq1": rq1_summary,
        "rq2_pairs": pair_manifest,
        "judge": judge_summary,
        "stability": stability_summary,
        "event_generation": events_payload.get("summary", {}),
        "repair": repair_summary,
        "repair_health": repair_health,
        "analysis": analysis,
        "paper_quality_flags": {
            "event_generation_variant_blind": (
                events_payload.get("summary", {}).get("generation_mode")
                == "variant_blind"
            ),
            "repair_oracle_exposed": False,
            "repair_requires_escape_clean": True,
            "repair_consistency_audit_diagnostic": True,
        },
    }
    _write_json(output_root / "smoke_summary.json", summary)
    print("[smoke] summary written:", output_root / "smoke_summary.json")
    print(json.dumps(_compact_summary(summary), indent=2))


def _prepare_smoke_dataset(source_dataset: Path, smoke_dataset: Path) -> None:
    if not source_dataset.is_dir():
        raise FileNotFoundError(f"Source dataset not found: {source_dataset}")
    if source_dataset.resolve().is_relative_to(smoke_dataset.resolve()):
        raise ValueError("Smoke output must not contain the source dataset")
    if smoke_dataset.exists() and any(
        not path.is_file() or path.name not in DEFAULT_TASKS for path in smoke_dataset.iterdir()
    ):
        raise ValueError(f"Unexpected files in smoke dataset: {smoke_dataset}")
    smoke_dataset.mkdir(parents=True, exist_ok=True)
    for filename in DEFAULT_TASKS:
        source = source_dataset / filename
        if not source.is_file():
            raise FileNotFoundError(f"Smoke task not found: {source}")
        shutil.copy2(source, smoke_dataset / filename)


def _display_path(path: Path, base: Path) -> str:
    try:
        return str(path.resolve().relative_to(base.resolve()))
    except ValueError:
        return str(path)


def _first_pair_task_names(pair_manifest: dict[str, Any], *, limit: int) -> set[str]:
    names: list[str] = []
    for pair in pair_manifest.get("pairs", []):
        task = str(pair.get("task") or "")
        if task and task not in names:
            names.append(task)
        if len(names) >= limit:
            break
    return set(names)


def _repair_health(repair_path: Path) -> dict[str, Any]:
    if not repair_path.is_file():
        return {"verified_escape_clean": 0, "consistency_audit_passed": 0}
    payload = json.loads(repair_path.read_text(encoding="utf-8"))
    records = payload.get("results", [])
    verified_escape_clean = 0
    consistency_audit_passed = 0
    for record in records:
        result = record.get("result", {}) if isinstance(record, dict) else {}
        if not isinstance(result, dict) or not result.get("verified"):
            continue
        audit = result.get("consistency_audit", {})
        if isinstance(audit, dict) and audit.get("passed"):
            consistency_audit_passed += 1
        escape_audit = audit.get("escape_audit", {}) if isinstance(audit, dict) else {}
        escape_clean = (
            isinstance(escape_audit, dict)
            and escape_audit.get("passed", False)
            and not escape_audit.get("new_escape_marker_count", 0)
            and not audit.get("banned_marker_count", 0)
        )
        if escape_clean:
            verified_escape_clean += 1
    return {
        "verified_escape_clean": verified_escape_clean,
        "consistency_audit_passed": consistency_audit_passed,
        "consistency_audit_note": (
            "Surface consistency is diagnostic for smoke runs; "
            "the pass criterion is Verus verification plus no new escape markers."
        ),
    }


def _compact_summary(summary: dict[str, Any]) -> dict[str, Any]:
    return {
        "rq1_verified_variants": summary["rq1"].get("verified_variants"),
        "rq1_tasks_with_2_verified": summary["rq1"].get(
            "tasks_with_two_or_more_verified_variants"
        ),
        "rq2_pair_count": summary["rq2_pairs"].get("pair_count"),
        "valid_events": summary["event_generation"].get("valid_events"),
        "generation_mode": summary["event_generation"].get("generation_mode"),
        "repair_attempts": summary["repair"].get("repair_attempts"),
        "repair_verified": summary["repair"].get("verified"),
        "repair_verified_escape_clean": summary["repair_health"].get(
            "verified_escape_clean"
        ),
        "repair_consistency_audit_passed": summary["repair_health"].get(
            "consistency_audit_passed"
        ),
        "analysis_pairs": summary["analysis"].get("pair_count"),
        "paper_quality_flags": summary["paper_quality_flags"],
    }


def _safe_slug(value: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", value).strip("_") or "smoke"


def _project_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
