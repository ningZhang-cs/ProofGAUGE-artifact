from __future__ import annotations

import argparse
from pathlib import Path

from proofgauge_rocq.core.json_io import read_json
from proofgauge_rocq.core.models import PipelineConfig
from proofgauge_rocq.core.validation import validate_pipeline_inputs
from proofgauge_rocq.pipelines.rq1_agent_generation import RQ1AgentGenerationPipeline
from proofgauge_rocq.runners.rocq_runner import require_coqc


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Rocq RQ1 with Codex-generated proof variants.")
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--samples", default=1, type=int)
    parser.add_argument("--workers", default=1, type=int)
    parser.add_argument(
        "--resume-existing",
        action="store_true",
        help="Reuse existing output/variants/*.v attempts instead of asking the agent again.",
    )
    args = parser.parse_args()
    if args.samples < 1 or args.workers < 1:
        parser.error("--samples and --workers must be positive.")

    config_path = args.config.resolve()
    config = PipelineConfig.from_dict(
        read_json(config_path),
        base_dir=config_path.parent,
    )
    try:
        validate_pipeline_inputs(config, "rq1-agent")
        require_coqc()
    except (ValueError, RuntimeError) as exc:
        parser.error(str(exc))
    results = RQ1AgentGenerationPipeline(config).run(
        args.output.resolve(),
        samples=args.samples,
        max_workers=args.workers,
        resume_existing=args.resume_existing,
    )
    successes = sum(1 for result in results if result.verifier.success is True)
    print(f"RQ1 agent variants: {successes}/{len(results)} verified -> {args.output}")


if __name__ == "__main__":
    main()
