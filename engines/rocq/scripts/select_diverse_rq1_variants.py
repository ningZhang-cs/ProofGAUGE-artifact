from __future__ import annotations

import argparse
import json
from pathlib import Path

from proofgauge_rocq.analysis.proof_diversity import (
    ProofDiversitySelector,
    build_filtered_rq1_payload,
)
from proofgauge_rocq.core.json_io import read_json, write_json


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(
            "Select the maximally different successful proof pair per theorem "
            "from an RQ1 agent_variants.json file."
        )
    )
    parser.add_argument("--rq1-json", required=True, type=Path)
    parser.add_argument("--output-json", required=True, type=Path)
    parser.add_argument(
        "--summary-json",
        default=None,
        type=Path,
        help="Optional detailed pair-selection summary.",
    )
    parser.add_argument(
        "--include-identical",
        action="store_true",
        help="Keep two variants even when all normalized proof blocks are identical.",
    )
    parser.add_argument(
        "--min-distance",
        default=0.0,
        type=float,
        help=(
            "Drop tasks whose most different proof pair is still below this "
            "normalized theorem-block distance."
        ),
    )
    parser.add_argument(
        "--top-fraction",
        default=1.0,
        type=float,
        help="Keep only the top fraction of selected proof pairs by distance.",
    )
    args = parser.parse_args()

    rq1_json = args.rq1_json.resolve()
    source = read_json(rq1_json)
    selected, pairs, summary = ProofDiversitySelector().select(
        source,
        rq1_base_dir=rq1_json.parent,
        include_identical=args.include_identical,
        min_distance=args.min_distance,
        top_fraction=args.top_fraction,
    )
    payload = build_filtered_rq1_payload(source, selected, summary=summary)
    write_json(args.output_json.resolve(), payload)
    if args.summary_json:
        write_json(
            args.summary_json.resolve(),
            {
                "source_rq1_json": str(rq1_json),
                "output_rq1_json": str(args.output_json.resolve()),
                "summary": summary,
                "selected_pairs": pairs,
            },
        )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
