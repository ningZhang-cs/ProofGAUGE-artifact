#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

from proofgauge_verus.analysis.repair_features import build_repair_dataset


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(
            "Build the non-agent proof selection input table. This only consumes "
            "existing repair_results.json and pairs.json artifacts."
        )
    )
    parser.add_argument("--repair-results", type=Path, required=True)
    parser.add_argument("--pairs", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--tag", default="frozen")
    parser.add_argument(
        "--label-strategy",
        choices=[
            "repair_effort",
            "patch_changed_lines",
            "patch_added_deleted",
            "proof_adaptation_lines",
            "proof_adaptation_patch_lines",
            "scaffold_changed_lines",
        ],
        default="proof_adaptation_lines",
        help=(
            "External maintainability label. repair_effort uses the original "
            "agent effort score; patch_changed_lines uses verified repair patch "
            "size; proof_adaptation_lines counts changed proof-body/scaffold "
            "lines after separating event-surface adoption."
        ),
    )
    args = parser.parse_args()

    dataset = build_repair_dataset(
        args.repair_results,
        args.pairs,
        label_strategy=args.label_strategy,
    )
    if dataset.audit["repair_attempts"] and not dataset.audit["trial_rows"]:
        parser.error("No repair inputs found. Check trial directories or archived repair_results.json paths.")
    args.output_dir.mkdir(parents=True, exist_ok=True)
    payload = {
        "audit": dataset.audit,
        "feature_names": dataset.feature_names,
        "rows": dataset.rows,
    }
    json_path = args.output_dir / f"repair_dataset_{args.tag}.json"
    csv_path = args.output_dir / f"repair_dataset_{args.tag}.csv"
    json_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    _write_csv(csv_path, dataset.rows)

    print(
        json.dumps(
            {
                "json": str(json_path),
                "csv": str(csv_path),
                "rows": len(dataset.rows),
                "trial_rows": dataset.audit["trial_rows"],
                "skipped_trials": dataset.audit["skipped_trials"],
                "input_source": dataset.audit["input_source"],
                "features": len(dataset.feature_names),
                "audit_passed": bool(
                    dataset.audit.get("feature_schema_audit", {}).get("passed")
                ),
                "oracle_exposed": dataset.audit.get("oracle_exposed"),
                "dropped_pair_events": dataset.audit.get("dropped_pair_events"),
                "label_strategy": dataset.audit.get("label_strategy"),
            },
            indent=2,
        )
    )


def _write_csv(path: Path, rows: list[dict[str, object]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    columns = sorted({key for row in rows for key in row})
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
