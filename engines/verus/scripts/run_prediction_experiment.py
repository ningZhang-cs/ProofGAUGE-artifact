#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
from pathlib import Path

from proofgauge_verus.analysis.prediction_experiment import (
    PredictionExperimentConfig,
    PredictionExperimentRunner,
)


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(
            "Run frozen-dataset proof selection: build strict pairwise rows, audit "
            "features, generate model proposals, evaluate, permute labels, and "
            "write report artifacts."
        )
    )
    parser.add_argument(
        "--repair-results",
        type=Path,
        default=Path(
            "datasets/maintainability-rq/"
            "verusage-sampled-100-rq2-event-repair-main/repair_results.json"
        ),
    )
    parser.add_argument(
        "--pairs",
        type=Path,
        default=Path("datasets/maintainability-rq/verusage-sampled-100-rq2-pairs-main/pairs.json"),
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("datasets/maintainability-rq/verusage-sampled-100-rq2-analysis-main"),
    )
    parser.add_argument("--tag", default="main")
    parser.add_argument("--seed", type=int, default=31)
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--permutations", type=int, default=100)
    parser.add_argument("--max-rows", type=int, default=None)
    args = parser.parse_args()

    result = PredictionExperimentRunner().run(
        PredictionExperimentConfig(
            repair_results_path=args.repair_results,
            pairs_path=args.pairs,
            output_dir=args.output_dir,
            tag=args.tag,
            seed=args.seed,
            folds=args.folds,
            permutations=args.permutations,
            max_rows=args.max_rows,
        )
    )
    print(
        json.dumps(
            {
                "best_proposal": (
                    result.best_result or {}
                ).get("proposal", {}).get("proposal_id"),
                "best_accuracy": (result.best_result or {}).get("metrics", {}).get("accuracy"),
                "best_auc": (result.best_result or {}).get("metrics", {}).get("auc"),
                "ab_flip_passed": result.ab_flip.get("passed"),
                "outputs": result.output_paths,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
