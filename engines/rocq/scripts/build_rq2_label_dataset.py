from __future__ import annotations

import argparse
import json
from pathlib import Path

from proofgauge_rocq.core.json_io import read_json, write_json


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Build pairwise maintainability labels from Rocq RQ2 repair results."
    )
    parser.add_argument("--pairs", required=True, type=Path)
    parser.add_argument("--repairs", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()

    pairs_payload = read_json(args.pairs.resolve())
    repair_payload = read_json(args.repairs.resolve())
    repairs = repair_payload.get("repairs", [])
    repair_index = {
        (item["task_id"], item["event_id"], item["variant_id"]): item
        for item in repairs
    }
    events_by_task: dict[str, set[str]] = {}
    for item in repairs:
        events_by_task.setdefault(item["task_id"], set()).add(item["event_id"])

    labels = []
    for pair in pairs_payload.get("pairs", []):
        task_id = pair["task_id"]
        for event_id in sorted(events_by_task.get(task_id, [])):
            left_id = pair["variant_a"]["variant_id"]
            right_id = pair["variant_b"]["variant_id"]
            left = repair_index.get((task_id, event_id, left_id))
            right = repair_index.get((task_id, event_id, right_id))
            if left is None or right is None:
                continue
            labels.append(_label_pair(pair, event_id, left, right))

    labelable = [item for item in labels if item["label"] != "unlabeled"]
    payload = {
        "source_pairs": str(args.pairs.resolve()),
        "source_repairs": str(args.repairs.resolve()),
        "pair_label_count": len(labels),
        "labelable_count": len(labelable),
        "labels": labels,
    }
    write_json(args.output.resolve(), payload)
    print(json.dumps({k: payload[k] for k in payload if k != "labels"}, indent=2))


def _label_pair(
    pair: dict[str, object],
    event_id: str,
    left: dict[str, object],
    right: dict[str, object],
) -> dict[str, object]:
    left_metrics = left["repair_metrics"]
    right_metrics = right["repair_metrics"]
    left_ok = bool(left_metrics.get("consistent_verified"))
    right_ok = bool(right_metrics.get("consistent_verified"))
    left_score = _score(left_metrics)
    right_score = _score(right_metrics)

    if left_ok and not right_ok:
        label = "A"
    elif right_ok and not left_ok:
        label = "B"
    elif left_ok and right_ok and left_score is not None and right_score is not None:
        if left_score < right_score:
            label = "A"
        elif right_score < left_score:
            label = "B"
        else:
            label = "tie"
    else:
        label = "unlabeled"

    return {
        "pair_id": pair["pair_id"],
        "task_id": pair["task_id"],
        "event_id": event_id,
        "variant_a": pair["variant_a"]["variant_id"],
        "variant_b": pair["variant_b"]["variant_id"],
        "label": label,
        "score_a": left_score,
        "score_b": right_score,
        "consistent_verified_a": left_ok,
        "consistent_verified_b": right_ok,
        "score_delta_b_minus_a": (
            right_score - left_score
            if isinstance(left_score, (int, float)) and isinstance(right_score, (int, float))
            else None
        ),
    }


def _score(metrics: dict[str, object]) -> float | None:
    value = metrics.get("repair_effort_score")
    return float(value) if isinstance(value, (int, float)) else None


if __name__ == "__main__":
    main()
