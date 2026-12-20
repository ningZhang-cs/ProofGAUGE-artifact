from __future__ import annotations

import argparse
import json
from pathlib import Path

from proofgauge_rocq.analysis.rq2_labels import RocqRQ2LabelAnalyzer, LabelAnalysisConfig


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Analyze Rocq RQ2 repair results into pairwise maintainability labels."
    )
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--repairs", required=True, type=Path)
    parser.add_argument("--output-dir", required=True, type=Path)
    parser.add_argument("--audit", default=None, type=Path)
    parser.add_argument("--tag", default="rocq_rq2")
    args = parser.parse_args()

    analyzer = RocqRQ2LabelAnalyzer()
    analysis = analyzer.analyze(
        LabelAnalysisConfig(
            config_path=args.config,
            repair_results_path=args.repairs,
            output_dir=args.output_dir,
            audit_path=args.audit,
            tag=args.tag,
        )
    )
    outputs = analyzer.write_outputs(analysis, args.output_dir, tag=args.tag)
    print(
        json.dumps(
            {
                "summary": analysis["summary"],
                "outputs": outputs,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
