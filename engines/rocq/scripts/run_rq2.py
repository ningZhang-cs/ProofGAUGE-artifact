from __future__ import annotations

import argparse
from pathlib import Path

from proofgauge_rocq.core.json_io import read_json
from proofgauge_rocq.core.models import PipelineConfig
from proofgauge_rocq.core.validation import validate_pipeline_inputs
from proofgauge_rocq.pipelines.rq2_events import RQ2EventRepairPipeline
from proofgauge_rocq.runners.rocq_runner import require_coqc


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Rocq maintainability RQ2.")
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--workers", default=1, type=int)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive.")

    config_path = args.config.resolve()
    config = PipelineConfig.from_dict(
        read_json(config_path),
        base_dir=config_path.parent,
    )
    try:
        validate_pipeline_inputs(config, "rq2")
        require_coqc()
    except (ValueError, RuntimeError) as exc:
        parser.error(str(exc))
    results = RQ2EventRepairPipeline(config).run(args.output.resolve(), max_workers=args.workers)
    print(f"RQ2 repairs: {len(results)} -> {args.output}")


if __name__ == "__main__":
    main()
