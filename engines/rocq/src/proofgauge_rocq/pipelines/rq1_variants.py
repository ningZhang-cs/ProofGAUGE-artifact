from __future__ import annotations

import csv
from pathlib import Path

from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics
from proofgauge_rocq.core.json_io import write_json
from proofgauge_rocq.core.models import PipelineConfig, VariantResult
from proofgauge_rocq.runners.verifier import RocqVerifier


class RQ1VariantPipeline:
    def __init__(self, config: PipelineConfig):
        self._config = config
        self._verifier = RocqVerifier(config.project)

    def run(self, output_dir: Path) -> list[VariantResult]:
        output_dir.mkdir(parents=True, exist_ok=True)
        dependency_records = self._verifier.compile_dependencies()
        results = [self._evaluate_variant(variant) for variant in self._config.variants]
        payload = {
            "dataset_id": self._config.dataset_id,
            "dependencies": [record.to_dict() for record in dependency_records],
            "variants": [result.to_dict() for result in results],
        }
        write_json(output_dir / "variants.json", payload)
        self._write_csv(output_dir / "variants.csv", results)
        self._write_report(output_dir / "variants.md", dependency_records, results)
        return results

    def _evaluate_variant(self, variant) -> VariantResult:
        content = variant.path.read_text()
        metrics = count_rocq_metrics(content)
        verifier = self._verifier.verify_absolute(variant.path)
        return VariantResult(
            task_id=variant.task_id,
            variant_id=variant.variant_id,
            theorem_name=variant.theorem_name,
            path=str(variant.path),
            source=variant.source,
            verifier=verifier,
            metrics=metrics,
        )

    def _write_csv(self, path: Path, results: list[VariantResult]) -> None:
        metric_names = sorted(results[0].metrics.keys()) if results else []
        fieldnames = [
            "task_id",
            "variant_id",
            "theorem_name",
            "path",
            "coqc_success",
            "elapsed_seconds",
            *metric_names,
        ]
        with path.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=fieldnames)
            writer.writeheader()
            for result in results:
                row = {
                    "task_id": result.task_id,
                    "variant_id": result.variant_id,
                    "theorem_name": result.theorem_name,
                    "path": result.path,
                    "coqc_success": result.verifier.success,
                    "elapsed_seconds": result.verifier.elapsed_seconds,
                }
                row.update(result.metrics)
                writer.writerow(row)

    def _write_report(
        self,
        path: Path,
        dependencies,
        results: list[VariantResult],
    ) -> None:
        lines = [
            "# Rocq RQ1 Variants\n",
            "\n",
            f"- dataset: `{self._config.dataset_id}`\n",
            f"- variants: {len(results)}\n",
            f"- dependencies: {len(dependencies)}\n",
            "\n",
            "| task | variant | coqc | seconds | proof lines | tactics | automation | scaffold | opacity |\n",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|\n",
        ]
        for result in results:
            elapsed = result.verifier.elapsed_seconds
            elapsed_text = f"{elapsed:.3f}" if isinstance(elapsed, (int, float)) else ""
            coqc = "pass" if result.verifier.success else "fail"
            lines.append(
                "| {task} | {variant} | {coqc} | {elapsed} | {proof_lines} | {tactics} | {automation} | {scaffold} | {opacity} |\n".format(
                    task=result.task_id,
                    variant=result.variant_id,
                    coqc=coqc,
                    elapsed=elapsed_text,
                    proof_lines=result.metrics["proof_lines"],
                    tactics=result.metrics["tactic_step_count"],
                    automation=result.metrics["automation_tactic_count"],
                    scaffold=result.metrics["structural_scaffold_score"],
                    opacity=result.metrics["automation_opacity_score"],
                )
            )
        path.write_text("".join(lines))
