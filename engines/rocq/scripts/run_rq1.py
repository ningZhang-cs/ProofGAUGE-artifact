from __future__ import annotations

import argparse
from pathlib import Path

from proofgauge_rocq.core.json_io import read_json
from proofgauge_rocq.core.models import PipelineConfig
from proofgauge_rocq.core.validation import validate_pipeline_inputs
from proofgauge_rocq.pipelines.rq1_variants import RQ1VariantPipeline
from proofgauge_rocq.runners.rocq_runner import require_coqc


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Rocq maintainability RQ1.")
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()

    config_path = args.config.resolve()
    config = PipelineConfig.from_dict(
        read_json(config_path),
        base_dir=config_path.parent,
    )
    try:
        validate_pipeline_inputs(config, "rq1")
        require_coqc()
    except (ValueError, RuntimeError) as exc:
        parser.error(str(exc))
    results = RQ1VariantPipeline(config).run(args.output.resolve())
    print(f"RQ1 variants: {len(results)} -> {args.output}")


if __name__ == "__main__":
    main()
