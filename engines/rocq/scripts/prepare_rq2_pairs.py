from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

from proofgauge_rocq.core.json_io import read_json, write_json


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Build same-task non-identical proof-variant pairs for RQ2 labels."
    )
    parser.add_argument("--rq1-json", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--max-pairs-per-task", default=10, type=int)
    args = parser.parse_args()

    rq1_path = args.rq1_json.resolve()
    variants = [
        item
        for item in read_json(rq1_path).get("variants", [])
        if item.get("verifier", {}).get("success") is True
    ]
    by_task: dict[str, list[dict[str, object]]] = {}
    for variant in variants:
        by_task.setdefault(str(variant["task_id"]), []).append(variant)

    pairs = []
    skipped_identical = 0
    for task_id, task_variants in sorted(by_task.items()):
        task_pairs = []
        for left, right in itertools.combinations(task_variants, 2):
            if _same_file(left["path"], right["path"]):
                skipped_identical += 1
                continue
            task_pairs.append(
                {
                    "pair_id": f"{task_id}__{left['variant_id']}__{right['variant_id']}",
                    "task_id": task_id,
                    "variant_a": _variant_ref(left),
                    "variant_b": _variant_ref(right),
                }
            )
            if len(task_pairs) >= args.max_pairs_per_task:
                break
        pairs.extend(task_pairs)

    payload = {
        "source_rq1_json": str(rq1_path),
        "variant_count": len(variants),
        "tasks_with_variants": len(by_task),
        "tasks_with_pairs": len({pair["task_id"] for pair in pairs}),
        "pair_count": len(pairs),
        "max_pairs_per_task": args.max_pairs_per_task,
        "skipped_identical_pairs": skipped_identical,
        "pairs": pairs,
    }
    write_json(args.output.resolve(), payload)
    print(json.dumps({k: payload[k] for k in payload if k != "pairs"}, indent=2))


def _variant_ref(variant: dict[str, object]) -> dict[str, object]:
    return {
        "task_id": variant["task_id"],
        "variant_id": variant["variant_id"],
        "path": variant["path"],
        "theorem_name": variant.get("theorem_name"),
        "source": variant.get("source"),
    }


def _same_file(left: object, right: object) -> bool:
    left_path = Path(str(left))
    right_path = Path(str(right))
    if not left_path.is_absolute():
        left_path = (Path.cwd() / left_path).resolve()
    if not right_path.is_absolute():
        right_path = (Path.cwd() / right_path).resolve()
    if not left_path.is_file() or not right_path.is_file():
        return False
    return " ".join(left_path.read_text().split()) == " ".join(right_path.read_text().split())


if __name__ == "__main__":
    main()
