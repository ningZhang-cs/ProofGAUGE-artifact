from __future__ import annotations

import argparse
import csv
import json
import shutil
from pathlib import Path

from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics, delta_metrics
from proofgauge_rocq.runners.rocq_runner import require_coqc, run_coqc


ROOT = Path(__file__).resolve().parents[1]
DATASET = ROOT / "datasets" / "maintainability-rq" / "smoke"
VARIANTS = DATASET / "variants"
EVENT = DATASET / "events" / "plus_zero_strengthen.json"
OUTPUT = ROOT.parents[1] / "runs" / "smoke" / "rocq-smoke"


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Verify both fixed Rocq smoke proofs.")
    parser.add_argument("--output-dir", type=Path, default=OUTPUT)
    args = parser.parse_args(argv)
    try:
        require_coqc()
    except RuntimeError as exc:
        parser.error(str(exc))
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    variant_paths = {
        "auto": VARIANTS / "plus_zero_auto.v",
        "explicit": VARIANTS / "plus_zero_explicit.v",
    }
    event = json.loads(EVENT.read_text())

    records = []
    metrics_by_variant = {}
    for variant_id, path in variant_paths.items():
        content = path.read_text()
        metrics = count_rocq_metrics(content)
        working_path = output / "variants" / path.name
        working_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, working_path)
        verifier = run_coqc(working_path).to_dict()
        metrics_by_variant[variant_id] = metrics
        records.append(
            {
                "task_id": event["task_id"],
                "variant_id": variant_id,
                "path": str(path.relative_to(ROOT)),
                "metrics": metrics,
                "verifier": verifier,
            }
        )

    pair = {
        "task_id": event["task_id"],
        "event_id": event["event_id"],
        "left_variant": "auto",
        "right_variant": "explicit",
        "label": {
            "more_maintainable": "explicit",
            "source": "smoke_design_expectation",
            "reason": event["expected_repair_signal"],
        },
        "delta_explicit_minus_auto": delta_metrics(
            metrics_by_variant["auto"],
            metrics_by_variant["explicit"],
        ),
    }

    summary = {
        "dataset": str(DATASET.relative_to(ROOT)),
        "event": event,
        "variants": records,
        "pair": pair,
    }

    (output / "metrics.json").write_text(json.dumps(summary, indent=2) + "\n")
    _write_csv(output / "metrics.csv", records)
    _write_report(output / "smoke_summary.md", summary)
    print(json.dumps(_compact_summary(summary), indent=2))
    failed = [record["variant_id"] for record in records if record["verifier"]["success"] is not True]
    if failed:
        raise SystemExit(
            f"Rocq smoke verification failed: {', '.join(failed)}. See {output / 'metrics.json'}"
        )


def _write_csv(path: Path, records: list[dict[str, object]]) -> None:
    metric_names = sorted(records[0]["metrics"].keys()) if records else []
    fieldnames = ["task_id", "variant_id", "path"] + metric_names
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        for record in records:
            row = {
                "task_id": record["task_id"],
                "variant_id": record["variant_id"],
                "path": record["path"],
            }
            row.update(record["metrics"])
            writer.writerow(row)


def _write_report(path: Path, summary: dict[str, object]) -> None:
    variants = summary["variants"]
    pair = summary["pair"]
    lines = [
        "# Rocq Maintainability Smoke\n",
        "\n",
        f"- dataset: `{summary['dataset']}`\n",
        f"- event: `{pair['event_id']}`\n",
        f"- label: `{pair['label']['more_maintainable']}` expected more maintainable\n",
        "\n",
        "## Variants\n",
        "\n",
        "| variant | coqc | proof lines | automation | scaffold | opacity |\n",
        "|---|---:|---:|---:|---:|---:|\n",
    ]
    for record in variants:
        metrics = record["metrics"]
        verifier = record["verifier"]
        if verifier["success"] is None:
            coqc = "skipped"
        else:
            coqc = "pass" if verifier["success"] else "fail"
        lines.append(
            "| {variant} | {coqc} | {proof_lines} | {automation} | {scaffold} | {opacity} |\n".format(
                variant=record["variant_id"],
                coqc=coqc,
                proof_lines=metrics["proof_lines"],
                automation=metrics["automation_tactic_count"],
                scaffold=metrics["structural_scaffold_score"],
                opacity=metrics["automation_opacity_score"],
            )
        )
    path.write_text("".join(lines))


def _compact_summary(summary: dict[str, object]) -> dict[str, object]:
    return {
        "dataset": summary["dataset"],
        "variants": [
            {
                "variant_id": record["variant_id"],
                "coqc": record["verifier"]["success"],
                "verifier_available": record["verifier"]["verifier_available"],
                "proof_lines": record["metrics"]["proof_lines"],
                "automation_tactic_count": record["metrics"]["automation_tactic_count"],
                "structural_scaffold_score": record["metrics"]["structural_scaffold_score"],
                "automation_opacity_score": record["metrics"]["automation_opacity_score"],
            }
            for record in summary["variants"]
        ],
        "expected_more_maintainable": summary["pair"]["label"]["more_maintainable"],
    }


if __name__ == "__main__":
    main()
