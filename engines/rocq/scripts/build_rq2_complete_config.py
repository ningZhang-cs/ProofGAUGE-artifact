from __future__ import annotations

import argparse
import collections
import json
import sys
from pathlib import Path
from typing import Any

from proofgauge_rocq.core.json_io import read_json, write_json
from proofgauge_rocq.core.models import ALLOWED_CHANGE_TYPES
from proofgauge_rocq.analysis.event_checks import precheck_passes


PAPER_CHANGE_TYPES = [
    "contract-evolution",
    "exec-behavior-evolution",
    "boundary-case-support",
    "representation-refactoring",
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Freeze a clean complete-theorem RQ2 config from one or more event configs."
    )
    parser.add_argument("--base-config", required=True, type=Path)
    parser.add_argument("--event-config", required=True, action="append", type=Path)
    parser.add_argument("--output-config", required=True, type=Path)
    parser.add_argument("--output-manifest", required=True, type=Path)
    parser.add_argument("--target-complete-tasks", default=113, type=int)
    parser.add_argument("--events-per-type", default=2, type=int)
    parser.add_argument("--dataset-id-suffix", default=None)
    parser.add_argument("--require-validation", action="store_true")
    args = parser.parse_args()

    print(json.dumps(build_complete_config(**vars(args)), indent=2))


def build_complete_config(
    *,
    base_config: Path,
    event_config: list[Path],
    output_config: Path,
    output_manifest: Path,
    target_complete_tasks: int,
    events_per_type: int,
    dataset_id_suffix: str | None = None,
    require_validation: bool = False,
) -> dict[str, Any]:
    if target_complete_tasks < 1 or events_per_type < 1:
        raise ValueError("Task and event targets must be positive")
    base_path = base_config.resolve()
    payload = read_json(base_path)
    dataset_id_suffix = dataset_id_suffix or f"complete{target_complete_tasks}"
    variants_by_task = _variants_by_task(payload.get("variants", []))
    if not variants_by_task:
        raise ValueError("base config must include RQ1 variants")

    candidates, sources = _load_clean_events(event_config)
    events_by_task = _events_by_task(candidates)
    task_order = _task_order_from_payload(payload)
    complete_tasks = _complete_tasks(
        events_by_task,
        variants_by_task,
        events_per_type=events_per_type,
        task_order=task_order,
    )
    if len(complete_tasks) < target_complete_tasks:
        raise ValueError(
            f"Only {len(complete_tasks)} complete tasks available; "
            f"target is {target_complete_tasks}."
        )
    selected_tasks = complete_tasks[:target_complete_tasks]
    selected_events = _select_events_for_tasks(
        events_by_task,
        selected_tasks,
        events_per_type=events_per_type,
    )
    selected_variants = [
        variant
        for task_id in selected_tasks
        for variant in sorted(
            variants_by_task[task_id],
            key=lambda item: str(item.get("variant_id", "")),
        )[:2]
    ]

    output_base = output_config.parent.resolve()
    final_config = {
        **payload,
        "dataset_id": f"{payload.get('dataset_id', 'coqstoq')}-{dataset_id_suffix}",
        "variants": [_relativize_variant(variant, base_path.parent, output_base) for variant in selected_variants],
        "events": [_relativize_event(event, output_base) for event in selected_events],
    }
    if payload.get("project", {}).get("root"):
        project = dict(payload["project"])
        project["root"] = str(_relative_or_absolute(base_path.parent / project["root"], output_base))
        final_config["project"] = project
    final_config.pop("agent_tasks", None)
    final_config.pop("hidden_oracles", None)
    final_config.pop("event_validations", None)

    hidden_oracles, validations = _selected_validations(selected_events, sources)
    if require_validation:
        for event_id, record in validations.items():
            check = record.get("pre_repair_check") or {}
            if (record.get("valid") is not True
                    or not Path(hidden_oracles.get(event_id, "")).is_file()
                    or (record.get("oracle_coqc") or {}).get("success") is not True
                    or not precheck_passes(2, check.get("failing_variants", 0),
                                           check.get("passing_variants", 0))):
                raise ValueError(f"Missing or failed event validation: {event_id}")
    manifest = {
        "schema": "rocq-rq2-complete-config-manifest-v1",
        "base_config": str(base_path),
        "event_configs": [str(path.resolve()) for path in event_config],
        "output_config": str(output_config.resolve()),
        "target_complete_tasks": target_complete_tasks,
        "events_per_type": events_per_type,
        "complete_tasks": len(selected_tasks),
        "events": len(selected_events),
        "variants": len(selected_variants),
        "repair_trials": len(selected_events) * 2,
        "events_by_type": dict(collections.Counter(event["change_type"] for event in selected_events)),
        "tasks_by_project": dict(collections.Counter(_project_of(task_id) for task_id in selected_tasks)),
        "task_ids": selected_tasks,
        "cleaning_policy": (
            "Dropped events with missing public changed_task/patch files, duplicate "
            "changed_task paths, unsupported change types, or tasks lacking two variants. "
            f"Selected {events_per_type} events per paper change type for each theorem unit."
        ),
    }
    write_json(output_config, final_config)
    write_json(
        output_manifest,
        {**manifest, "hidden_oracles": hidden_oracles, "event_validations": validations},
    )
    return manifest


def _variants_by_task(variants: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    grouped: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for variant in variants:
        grouped[str(variant["task_id"])].append(variant)
    return {task_id: items for task_id, items in grouped.items() if len(items) >= 2}


def _load_clean_events(paths: list[Path]) -> tuple[list[dict[str, Any]], dict[str, Path]]:
    by_event_id: dict[str, dict[str, Any]] = {}
    sources: dict[str, Path] = {}
    for path in paths:
        config = read_json(path)
        manifest_path = path.resolve().with_suffix(".manifest.json")
        for event in _path_clean_events(config.get("events", []), manifest_path.parent):
            event_id = str(event["event_id"])
            if event_id not in by_event_id:
                by_event_id[event_id] = event
                sources[event_id] = manifest_path
    return list(by_event_id.values()), sources


def _selected_validations(
    events: list[dict[str, Any]], sources: dict[str, Path]
) -> tuple[dict[str, str], dict[str, dict[str, Any]]]:
    batches: dict[Path, dict[str, str]] = collections.defaultdict(dict)
    for event in events:
        event_id = str(event["event_id"])
        batches[sources[event_id]][event_id] = str(event["task_id"])

    hidden_oracles = {}
    validations = {}
    for path, selected in batches.items():
        source = read_json(path) if path.is_file() else {}
        paths = source.get("hidden_oracles", {})
        records = source.get("event_validations", {})
        if isinstance(source.get("events"), list):
            records = {}
            for record in source["events"]:
                event_id = str(record.get("event_id", ""))
                if event_id not in selected:
                    continue
                if event_id in records:
                    raise ValueError(f"Ambiguous validation for {event_id} in {path}")
                records[event_id] = record

        for event_id, task_id in selected.items():
            record = records.get(event_id, {})
            if str(record.get("task_id", task_id)) != task_id:
                raise ValueError(f"Validation task mismatch for {event_id} in {path}")
            oracle = paths.get(event_id) or record.get("oracle_path")
            if oracle:
                hidden_oracles[event_id] = str((path.parent / oracle).resolve())
            validations[event_id] = {
                "task_id": task_id,
                "source_manifest": record.get("source_manifest", str(path)),
                "valid": record.get("valid"),
                "issues": record.get("issues"),
                "oracle_coqc": record.get("oracle_coqc"),
                "pre_repair_check": record.get("pre_repair_check"),
            }
    missing_files = len(events) - sum(Path(p).is_file() for p in hidden_oracles.values())
    missing_checks = sum(row["oracle_coqc"] is None for row in validations.values())
    if missing_files or missing_checks:
        print(
            f"Selected events: {len(events)}, missing oracle files: {missing_files}, "
            f"missing oracle verification records: {missing_checks}",
            file=sys.stderr,
        )
    return hidden_oracles, validations


def _path_clean_events(events: list[dict[str, Any]], base_dir: Path) -> list[dict[str, Any]]:
    path_groups: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for event in events:
        changed_path = str(event.get("edit", {}).get("changed_task_path", ""))
        path_groups[changed_path].append(event)

    clean = []
    for changed_path, group in path_groups.items():
        if not changed_path or len(group) != 1:
            continue
        event = group[0]
        edit = event.get("edit", {})
        patch_path = str(edit.get("patch_path", ""))
        if not _exists(base_dir, changed_path) or (patch_path and not _exists(base_dir, patch_path)):
            continue
        if event.get("change_type") not in ALLOWED_CHANGE_TYPES:
            continue
        clean.append(_absolutize_event(event, base_dir))
    return clean


def _exists(base_dir: Path, value: str) -> bool:
    path = Path(value)
    if not path.is_absolute():
        path = base_dir / path
    return path.is_file()


def _absolutize_event(event: dict[str, Any], base_dir: Path) -> dict[str, Any]:
    copied = json.loads(json.dumps(event))
    edit = copied["edit"]
    for key in ("changed_task_path", "patch_path"):
        if edit.get(key):
            path = Path(str(edit[key]))
            if not path.is_absolute():
                path = base_dir / path
            edit[key] = str(path.resolve())
    return copied


def _events_by_task(events: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    grouped: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for event in events:
        grouped[str(event["task_id"])].append(event)
    return grouped


def _task_order_from_payload(payload: dict[str, Any]) -> dict[str, int]:
    order: dict[str, int] = {}
    for item in payload.get("agent_tasks", []):
        tid = str(item.get("task_id", ""))
        if tid and tid not in order:
            order[tid] = len(order)
    for item in payload.get("variants", []):
        tid = str(item.get("task_id", ""))
        if tid and tid not in order:
            order[tid] = len(order)
    return order


def _complete_tasks(
    events_by_task: dict[str, list[dict[str, Any]]],
    variants_by_task: dict[str, list[dict[str, Any]]],
    *,
    events_per_type: int,
    task_order: dict[str, int] | None = None,
) -> list[str]:
    complete = []
    for task_id, events in events_by_task.items():
        if task_id not in variants_by_task:
            continue
        counts = collections.Counter(event["change_type"] for event in events)
        if all(counts[change_type] >= events_per_type for change_type in PAPER_CHANGE_TYPES):
            complete.append(task_id)
    if task_order:
        complete.sort(key=lambda tid: (task_order.get(tid, 10**9), tid))
    else:
        complete.sort()
    return complete


def _select_events_for_tasks(
    events_by_task: dict[str, list[dict[str, Any]]],
    task_ids: list[str],
    *,
    events_per_type: int,
) -> list[dict[str, Any]]:
    selected = []
    for task_id in task_ids:
        events = sorted(events_by_task[task_id], key=lambda event: str(event["event_id"]))
        for change_type in PAPER_CHANGE_TYPES:
            matching = [event for event in events if event["change_type"] == change_type]
            selected.extend(matching[:events_per_type])
    return selected


def _relativize_variant(variant: dict[str, Any], source: Path, output_base: Path) -> dict[str, Any]:
    copied = json.loads(json.dumps(variant))
    if copied.get("path"):
        copied["path"] = str(_relative_or_absolute(source / copied["path"], output_base))
    return copied


def _relativize_event(event: dict[str, Any], output_base: Path) -> dict[str, Any]:
    copied = json.loads(json.dumps(event))
    edit = copied["edit"]
    for key in ("changed_task_path", "patch_path"):
        if edit.get(key):
            edit[key] = str(_relative_or_absolute(Path(str(edit[key])), output_base))
    return copied


def _relative_or_absolute(path: Path, base_dir: Path) -> Path:
    try:
        return path.resolve().relative_to(base_dir.resolve())
    except ValueError:
        return path.resolve()


def _project_of(task_id: str) -> str:
    for marker in ("__theories__", "__src__"):
        if marker in task_id:
            return task_id.split(marker, 1)[0]
    return task_id.split("__", 1)[0]


if __name__ == "__main__":
    main()
