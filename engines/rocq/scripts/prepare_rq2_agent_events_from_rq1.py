from __future__ import annotations

import argparse
import json
from dataclasses import replace
from pathlib import Path

from build_rq2_complete_config import PAPER_CHANGE_TYPES, build_complete_config
from plan_rq2_completion import plan_completion

from proofgauge_rocq.core.json_io import read_json
from proofgauge_rocq.core.models import PipelineConfig
from proofgauge_rocq.core.validation import validate_pipeline_inputs
from proofgauge_rocq.pipelines.maintenance_events import (
    AgentRocqMaintenanceEventGenerator,
    AgentEventGenerationConfig,
)
from proofgauge_rocq.runners.rocq_runner import require_coqc


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Generate Rocq RQ2 maintenance events with an external agent."
    )
    parser.add_argument("--base-config", required=True, type=Path)
    parser.add_argument("--rq1-json", required=True, type=Path)
    parser.add_argument("--output-config", required=True, type=Path)
    parser.add_argument("--events-per-task", default=1, type=int)
    parser.add_argument("--target-complete-tasks", type=int,
                        help="Select complete tasks after filling missing category slots.")
    parser.add_argument("--completion-rounds", type=int, default=1)
    parser.add_argument("--workers", default=1, type=int)
    parser.add_argument("--limit", default=0, type=int, help="0 means no task limit.")
    parser.add_argument(
        "--agent-type",
        default=None,
        choices=["codex", "codex_cli", "claude", "claude_code", "opencode"],
    )
    parser.add_argument("--model", default=None)
    parser.add_argument("--reasoning-effort", choices=["low", "medium", "high", "xhigh"])
    parser.add_argument("--timeout-seconds", default=None, type=int)
    parser.add_argument(
        "--change-plan",
        default=None,
        type=Path,
        help=(
            "Optional JSON plan mapping task_id to exact change_type quotas. "
            "When present, only planned tasks are generated."
        ),
    )
    parser.add_argument(
        "--balance-change-types",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Distribute assigned event categories evenly across the four paper types.",
    )
    parser.add_argument("--overwrite", action="store_true")
    args = parser.parse_args()
    if args.events_per_task < 1 or args.workers < 1 or args.limit < 0:
        parser.error("--events-per-task and --workers must be positive; --limit must be non-negative.")
    if args.target_complete_tasks is not None:
        if args.target_complete_tasks < 1 or args.completion_rounds < 0:
            parser.error("Expected a positive target and non-negative completion rounds")
        if args.limit and args.limit < args.target_complete_tasks:
            parser.error("Task limit is lower than the target number of complete tasks.")
        if args.change_plan or not args.balance_change_types or args.events_per_task % len(PAPER_CHANGE_TYPES):
            parser.error("Completion requires balanced events, a multiple of four slots and no external plan")
    try:
        base_path = args.base_config.resolve()
        base = PipelineConfig.from_dict(read_json(base_path), base_dir=base_path.parent)
        validate_pipeline_inputs(base, "rq1-agent")
        if not args.rq1_json.is_file():
            raise ValueError(f"Missing RQ1 results: {args.rq1_json}. Run the rq1-agent stage first.")
        if args.target_complete_tasks and len(base.agent_tasks) < args.target_complete_tasks:
            parser.error("Insufficient tasks. Prepare the paper inputs with --paper-projects or lower the target.")
        require_coqc()
    except (OSError, ValueError, RuntimeError) as exc:
        parser.error(str(exc))

    config = AgentEventGenerationConfig(
        base_config_path=args.base_config,
        rq1_json_path=args.rq1_json,
        output_config_path=args.output_config,
        events_per_task=args.events_per_task,
        max_workers=args.workers,
        limit=args.limit,
        agent_type=args.agent_type,
        model=args.model,
        reasoning_effort=args.reasoning_effort,
        timeout_seconds=args.timeout_seconds,
        balance_change_types=args.balance_change_types,
        overwrite=args.overwrite,
        change_plan_path=args.change_plan,
    )
    generator = AgentRocqMaintenanceEventGenerator()
    if args.target_complete_tasks is not None:
        summary = generate_complete(generator, config, args.target_complete_tasks, args.completion_rounds)
        print(json.dumps(summary, indent=2))
        return
    manifest = generator.generate(config)
    print(json.dumps(manifest["summary"], indent=2))
    if not manifest["summary"]["valid_events"]:
        raise SystemExit("No valid maintenance events generated; inspect the event manifest before repair.")


def generate_complete(generator, config: AgentEventGenerationConfig, target: int, rounds: int):
    output = config.output_config_path.resolve()
    initial = output.parent / "initial" / output.name
    batches = [initial]
    per_type = config.events_per_task // len(PAPER_CHANGE_TYPES)
    generator.generate(replace(config, output_config_path=initial))
    for number in range(1, rounds + 1):
        prefix = f"completion_s{number}"
        folder = output.parent / prefix
        plan = folder / "plan.json"
        summary = plan_completion(
            base_config=initial, event_config=batches, target_complete_tasks=target,
            events_per_type=per_type, event_id_prefix=prefix, output_plan=plan,
            output_summary=folder / "summary.json",
        )
        if not summary["planned_tasks"]:
            break
        batch = folder / "events" / output.name
        generator.generate(replace(config, output_config_path=batch, change_plan_path=plan, limit=0))
        batches.append(batch)
    return build_complete_config(
        base_config=initial, event_config=batches, output_config=output,
        output_manifest=output.with_suffix(".manifest.json"), target_complete_tasks=target,
        events_per_type=per_type, require_validation=True,
    )


if __name__ == "__main__":
    main()
