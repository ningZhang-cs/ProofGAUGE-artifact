from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path
from typing import Any

from proofgauge_rocq.core.json_io import read_json, write_json
from build_rq2_complete_config import (
    PAPER_CHANGE_TYPES,
    _load_clean_events,
    _project_of,
    _task_order_from_payload,
)


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(
            "Build a minimal RQ2 completion plan for theorem-level units with "
            "two valid events per paper change type."
        )
    )
    parser.add_argument("--base-config", required=True, type=Path)
    parser.add_argument(
        "--event-config",
        required=True,
        action="append",
        type=Path,
        help="Existing RQ2 event config. May be passed more than once.",
    )
    parser.add_argument("--output-plan", required=True, type=Path)
    parser.add_argument("--output-summary", required=True, type=Path)
    parser.add_argument("--target-complete-tasks", default=113, type=int)
    parser.add_argument("--events-per-type", default=2, type=int)
    parser.add_argument("--event-id-prefix", default="completion_s1")
    args = parser.parse_args()

    print(json.dumps(plan_completion(**vars(args)), indent=2))


def plan_completion(
    *,
    base_config: Path,
    event_config: list[Path],
    output_plan: Path,
    output_summary: Path,
    target_complete_tasks: int,
    events_per_type: int,
    event_id_prefix: str,
) -> dict[str, Any]:
    if target_complete_tasks < 1 or events_per_type < 1:
        raise ValueError("Task and event targets must be positive")
    base_payload = read_json(base_config)
    eligible_tasks = _eligible_tasks(base_payload)
    task_order = _task_order_from_payload(base_payload)
    events, _ = _load_clean_events(event_config)
    events_by_task = _events_by_task(events, eligible_tasks)
    complete, incomplete = _rank_tasks(events_by_task, events_per_type, task_order=task_order)

    needed = max(0, target_complete_tasks - len(complete))
    buffer_count = min(len(incomplete), max(needed * 2, needed + 5)) if needed else 0
    chosen = incomplete[:buffer_count]
    if needed and len(incomplete) < needed:
        raise ValueError(
            f"Only {len(complete) + len(incomplete)} tasks can be completed from "
            f"existing event-bearing tasks; target is {target_complete_tasks}."
        )

    plan_tasks = {
        task_id: _expand_missing(missing)
        for _, _, task_id, missing, _counts in chosen
    }
    plan = {
        "schema": "rocq-rq2-completion-plan-v1",
        "target_complete_tasks": target_complete_tasks,
        "events_per_type": events_per_type,
        "paper_change_types": PAPER_CHANGE_TYPES,
        "event_id_prefix": event_id_prefix,
        "tasks": plan_tasks,
    }
    summary = {
        "target_complete_tasks": target_complete_tasks,
        "events_per_type": events_per_type,
        "already_complete_tasks": len(complete),
        "planned_tasks": len(plan_tasks),
        "planned_event_slots": sum(len(items) for items in plan_tasks.values()),
        "planned_missing_by_type": dict(
            collections.Counter(
                change_type
                for items in plan_tasks.values()
                for change_type in items
            )
        ),
        "already_complete_by_project": dict(
            collections.Counter(_project_of(task_id) for task_id in complete)
        ),
        "planned_by_project": dict(
            collections.Counter(_project_of(task_id) for task_id in plan_tasks)
        ),
        "candidate_pool_by_missing_slots": dict(
            sorted(collections.Counter(item[0] for item in incomplete).items())
        ),
        "selected_tasks": [
            {
                "task_id": task_id,
                "project": _project_of(task_id),
                "current_events": event_count,
                "missing_slots": missing_total,
                "missing_by_type": missing,
                "current_by_type": counts,
            }
            for missing_total, event_count, task_id, missing, counts in chosen
        ],
    }
    write_json(output_plan, plan)
    write_json(output_summary, summary)
    return summary


def _eligible_tasks(base_config: dict[str, Any]) -> set[str]:
    variants_by_task = collections.Counter(
        item["task_id"] for item in base_config.get("variants", [])
    )
    if not variants_by_task:
        variants_by_task = collections.Counter(
            item["task_id"] for item in base_config.get("agent_tasks", [])
        )
    return {task_id for task_id, count in variants_by_task.items() if count >= 2}


def _events_by_task(
    events: list[dict[str, Any]],
    eligible_tasks: set[str],
) -> dict[str, list[dict[str, Any]]]:
    grouped: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for event in events:
        task_id = str(event.get("task_id", ""))
        if task_id in eligible_tasks:
            grouped[task_id].append(event)
    return grouped


def _rank_tasks(
    events_by_task: dict[str, list[dict[str, Any]]],
    events_per_type: int,
    *,
    task_order: dict[str, int] | None = None,
) -> tuple[list[str], list[tuple[int, int, str, dict[str, int], dict[str, int]]]]:
    complete: list[str] = []
    incomplete: list[tuple[int, int, str, dict[str, int], dict[str, int]]] = []
    for task_id, events in events_by_task.items():
        counts = collections.Counter(str(event.get("change_type")) for event in events)
        missing = {
            change_type: max(0, events_per_type - counts[change_type])
            for change_type in PAPER_CHANGE_TYPES
        }
        missing_total = sum(missing.values())
        current_total = sum(min(counts[change_type], events_per_type) for change_type in PAPER_CHANGE_TYPES)
        if missing_total == 0:
            complete.append(task_id)
        else:
            incomplete.append(
                (
                    missing_total,
                    current_total,
                    task_id,
                    missing,
                    {change_type: counts[change_type] for change_type in PAPER_CHANGE_TYPES},
                )
            )
    if task_order:
        incomplete.sort(key=lambda item: (item[0], -item[1], task_order.get(item[2], 10**9), item[2]))
        complete.sort(key=lambda tid: (task_order.get(tid, 10**9), tid))
    else:
        incomplete.sort(key=lambda item: (item[0], -item[1], item[2]))
        complete.sort()
    return complete, incomplete


def _expand_missing(missing: dict[str, int]) -> list[str]:
    expanded = []
    for change_type in PAPER_CHANGE_TYPES:
        expanded.extend([change_type] * int(missing.get(change_type, 0)))
    return expanded


if __name__ == "__main__":
    main()
