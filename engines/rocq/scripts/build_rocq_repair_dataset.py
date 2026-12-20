#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any


EVENT_TYPES = (
    "boundary-case-support",
    "contract-evolution",
    "exec-behavior-evolution",
    "representation-refactoring",
)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Convert Rocq RQ2 labels to a repair dataset."
    )
    parser.add_argument("--analysis-json", type=Path, required=True)
    parser.add_argument(
        "--strategy",
        choices=[
            "survival_aware_proof_adaptation",
            "repair_required_proof_adaptation",
            "agent_effort",
        ],
        default="survival_aware_proof_adaptation",
    )
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    analysis = _read_json(args.analysis_json)
    raw_rows = analysis["strategies"][args.strategy]["strict_rows"]
    config = _read_optional_json(analysis.get("source", {}).get("config"))
    task_projects = _task_project_map(config)

    delta_features = sorted({
        key
        for row in raw_rows
        for key in row
        if key.startswith("delta_") and _is_number(row.get(key))
    })
    event_features = [f"event_type_{event_type}" for event_type in EVENT_TYPES]
    feature_names = [*delta_features, *event_features]

    rows = [
        _convert_row(
            row,
            strategy=args.strategy,
            task_projects=task_projects,
            feature_names=feature_names,
        )
        for row in raw_rows
        if row.get("label") in {"A", "B"}
    ]
    payload = {
        "audit": {
            "source_analysis": str(args.analysis_json.resolve()),
            "source_config": analysis.get("source", {}).get("config"),
            "strategy": args.strategy,
            "subset": "strict",
            "source_summary": {
                key: value
                for key, value in analysis.get("summary", {}).items()
                if key != "label_strategies"
            },
            "rows": len(rows),
            "tasks": len({row["task"] for row in rows}),
            "projects": sorted({row.get("project_id", "unknown") for row in rows}),
            "feature_count": len(feature_names),
            "event_type_features": event_features,
        },
        "feature_names": feature_names,
        "rows": rows,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "output": str(args.output),
                "rows": len(rows),
                "tasks": payload["audit"]["tasks"],
                "projects": payload["audit"]["projects"],
                "features": len(feature_names),
            },
            indent=2,
        )
    )


def _convert_row(
    row: dict[str, Any],
    *,
    strategy: str,
    task_projects: dict[str, str],
    feature_names: list[str],
) -> dict[str, Any]:
    task = str(row["task_id"])
    variant_a = str(row["variant_a"])
    variant_b = str(row["variant_b"])
    event_type = str(row.get("event_type", "unknown"))
    pair_id = f"{task}__{variant_a}__{variant_b}"
    converted: dict[str, Any] = {
        "task": task,
        "project_id": task_projects.get(task, _project_from_task_id(task)),
        "pair_id": pair_id,
        "event_id": row["event_id"],
        "event_type": event_type,
        "variant_a": variant_a,
        "variant_b": variant_b,
        "label_a_better": 1 if row["label"] == "A" else 0,
        "label_strategy": strategy,
        "label_score_a": row.get("label_score_a"),
        "label_score_b": row.get("label_score_b"),
        "label_score_gap": row.get("label_score_gap"),
        "relative_label_gap": row.get("relative_label_gap"),
        "pre_repair_success_a": row.get("pre_repair_success_a"),
        "pre_repair_success_b": row.get("pre_repair_success_b"),
        "consistent_verified_a": row.get("consistent_verified_a"),
        "consistent_verified_b": row.get("consistent_verified_b"),
        "proof_adaptation_lines_a": row.get("proof_adaptation_lines_a"),
        "proof_adaptation_lines_b": row.get("proof_adaptation_lines_b"),
        "agent_effort_score_a": row.get("agent_effort_score_a"),
        "agent_effort_score_b": row.get("agent_effort_score_b"),
    }
    for feature in feature_names:
        if feature.startswith("event_type_"):
            converted[feature] = 1.0 if feature == f"event_type_{event_type}" else 0.0
        else:
            converted[feature] = _number(row.get(feature))
    return converted


def _task_project_map(config: dict[str, Any]) -> dict[str, str]:
    mapping: dict[str, str] = {}
    for item in config.get("variants", []):
        task = str(item.get("task_id", ""))
        if not task:
            continue
        source = str(item.get("source", ""))
        mapping[task] = _project_from_source(source) or _project_from_task_id(task)
    return mapping


def _project_from_source(source: str) -> str | None:
    match = re.search(r"CoqStoq\s+([^/\s]+)", source)
    return match.group(1) if match else None


def _project_from_task_id(task_id: str) -> str:
    normalized = task_id.replace("_", "-")
    for prefix in (
        "coq-community-buchberger",
        "coq-community-coq-ext-lib",
        "coq-community-dblib",
        "coq-community-qarith-stern-brocot",
        "coq-community-stalmarck",
        "coq-community-zorns-lemma",
        "coq-community-fourcolor",
        "coq-community-math-classes",
    ):
        if normalized.startswith(prefix):
            return prefix
    return task_id.split("__", 1)[0]


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _read_optional_json(path: str | None) -> dict[str, Any]:
    if not path:
        return {}
    json_path = Path(path)
    return _read_json(json_path) if json_path.is_file() else {}


def _is_number(value: Any) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def _number(value: Any) -> float:
    if isinstance(value, bool):
        return float(int(value))
    if isinstance(value, (int, float)):
        return float(value)
    return 0.0


if __name__ == "__main__":
    main()
