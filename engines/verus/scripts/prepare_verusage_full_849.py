#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import shutil
import sys
from collections import Counter
from datetime import UTC, datetime
from pathlib import Path
from typing import Any


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Prepare benchmarks/verusage-maintainability-full-849."
    )
    parser.add_argument(
        "--source-root",
        type=Path,
        required=True,
        help="Official VeruSAGE-Bench directory with tasks/ and tasks.jsonl.",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("benchmarks/verusage-maintainability-full-849"),
    )
    parser.add_argument("--overwrite", action="store_true")
    parser.add_argument(
        "--skip-ground-truth-metrics",
        action="store_true",
        help="Copy ground truth but skip static metric computation for speed.",
    )
    args = parser.parse_args()

    project_root = _project_root()
    output_dir = _resolve_project_path(project_root, args.output_dir)

    manifest = prepare_verusage_full_849(
        source_root=args.source_root.resolve(),
        output_dir=output_dir,
        overwrite=args.overwrite,
        compute_ground_truth_metrics=not args.skip_ground_truth_metrics,
    )
    print(json.dumps({
        "benchmark": str(output_dir),
        "tasks": manifest["total_tasks"],
        "projects": manifest["quality_summary"]["project_counts"],
        "manifest": str(output_dir / "manifest.json"),
    }, indent=2))


def prepare_verusage_full_849(
    *,
    source_root: Path,
    output_dir: Path,
    overwrite: bool = False,
    compute_ground_truth_metrics: bool = True,
) -> dict[str, Any]:
    tasks_dir = source_root / "tasks"
    tasks_jsonl = source_root / "tasks.jsonl"
    if not source_root.is_dir():
        raise FileNotFoundError(f"VeruSAGE source root not found: {source_root}")
    if not tasks_dir.is_dir():
        raise FileNotFoundError(f"VeruSAGE tasks directory not found: {tasks_dir}")
    if not tasks_jsonl.is_file():
        raise FileNotFoundError(f"VeruSAGE tasks.jsonl not found: {tasks_jsonl}")

    if output_dir.exists() and not overwrite:
        raise FileExistsError(f"{output_dir} already exists. Pass --overwrite to rebuild it.")
    if source_root.resolve().is_relative_to(output_dir.resolve()) or output_dir.resolve().is_relative_to(source_root.resolve()):
        raise ValueError("Output directory overlaps the source benchmark")

    entries_by_filename = _load_entries_by_filename(tasks_jsonl)
    task_paths = sorted(tasks_dir.glob("*.rs"))
    if len(task_paths) != 849:
        raise ValueError(f"Expected 849 VeruSAGE tasks, found {len(task_paths)}")

    missing = [task.name for task in task_paths if task.name not in entries_by_filename]
    if missing:
        raise ValueError("Tasks missing from tasks.jsonl: " + ", ".join(missing[:10]))
    for task in task_paths:
        if not entries_by_filename[task.name].get("ground_truth"):
            raise ValueError(f"Missing ground truth for {task.name}")

    if output_dir.exists():
        if any(output_dir.iterdir()) and not (output_dir / "manifest.json").is_file():
            raise ValueError(f"Refusing to overwrite a non-benchmark directory: {output_dir}")
        shutil.rmtree(output_dir)
    output_dir.mkdir(parents=True)
    ground_truth_dir = output_dir / "ground_truth"
    ground_truth_dir.mkdir()

    task_records: list[dict[str, Any]] = []
    for task_path in task_paths:
        entry = entries_by_filename[task_path.name]
        raw_task = task_path.read_text(encoding="utf-8")
        ground_truth = str(entry["ground_truth"])

        target_task = output_dir / task_path.name
        target_ground_truth = ground_truth_dir / task_path.name
        target_task.write_text(raw_task, encoding="utf-8")
        target_ground_truth.write_text(ground_truth, encoding="utf-8")

        metrics = (
            _count_ground_truth_metrics(ground_truth)
            if compute_ground_truth_metrics
            else {}
        )
        task_records.append({
            "task_id": entry.get("task_id") or task_path.stem,
            "project": entry.get("project"),
            "project_name": entry.get("project_name"),
            "module": entry.get("module"),
            "target_function": entry.get("target_function"),
            "benchmark_file": task_path.name,
            "task_path": str(target_task),
            "ground_truth_path": str(target_ground_truth),
            "original_task_path": entry.get("file_path"),
            "ground_truth_metrics": metrics,
            "sha1_task": _sha1(raw_task),
            "sha1_ground_truth": _sha1(ground_truth),
        })

    project_counts = dict(sorted(Counter(
        str(record.get("project") or "unknown") for record in task_records
    ).items()))
    metric_records = [
        record["ground_truth_metrics"]
        for record in task_records
        if record.get("ground_truth_metrics")
    ]
    manifest = {
        "name": "verusage-maintainability-full-849",
        "benchmark": "verusage-maintainability-full-849",
        "status": "ACTIVE full official VeruSAGE-Bench dataset for paper-scale RQ1/RQ2 runs",
        "created_at": datetime.now(UTC).strftime("%Y-%m-%d"),
        "description": (
            "849 raw VeruSAGE-Bench tasks bundled with ProofGAUGE for "
            "paper-scale proof maintainability experiments."
        ),
        "source": {
            "kind": "VeruSAGE-Bench",
            "source_root": str(source_root),
            "tasks_dir": str(tasks_dir),
            "tasks_jsonl": str(tasks_jsonl),
            "selection_policy": (
                "Use every official task in VeruSAGE-Bench/tasks. RQ1/RQ2 "
                "eligibility filtering is performed after agent generation, "
                "not during benchmark construction."
            ),
        },
        "total_tasks": len(task_records),
        "quality_summary": {
            "total_tasks": len(task_records),
            "project_counts": project_counts,
            "avg_ground_truth_total_lines": _mean_metric(metric_records, "total_lines"),
            "avg_ground_truth_proof_lines": _mean_metric(metric_records, "proof_lines"),
            "avg_ground_truth_proof_burden_score": _mean_metric(
                metric_records,
                "proof_burden_score",
            ),
            "avg_ground_truth_smt_fragility_score": _mean_metric(
                metric_records,
                "smt_fragility_score",
            ),
        },
        "research_protocol": {
            "RQ1": (
                "Generate repeated verified proof variants for each task; keep "
                "only tasks with at least two non-identical verified variants."
            ),
            "RQ2": (
                "Generate variant-blind verified-program evolution events; keep "
                "only audited valid events and clean repair trials."
            ),
            "proof_selection": (
                "Train and evaluate maintainability predictors from audited "
                "pairwise repair-cost labels and atomic proof/event features."
            ),
        },
        "tasks": task_records,
    }
    _write_json(output_dir / "manifest.json", manifest)
    return manifest


def _load_entries_by_filename(tasks_jsonl: Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    with tasks_jsonl.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, start=1):
            if not line.strip():
                continue
            entry = json.loads(line)
            filename = Path(str(entry.get("file_path") or "")).name
            if not filename:
                raise ValueError(f"Missing file_path at {tasks_jsonl}:{line_number}")
            entries[filename] = entry
    return entries


def _count_ground_truth_metrics(content: str) -> dict[str, Any]:
    sys.path.insert(0, str(_project_root() / "src"))
    from proofgauge_verus.analysis.maintainability_metrics import (
        count_maintainability_metrics,
    )

    return count_maintainability_metrics(content)


def _mean_metric(metrics: list[dict[str, Any]], key: str) -> float | None:
    values = [
        float(item[key])
        for item in metrics
        if isinstance(item.get(key), int | float)
    ]
    return sum(values) / len(values) if values else None


def _sha1(content: str) -> str:
    import hashlib

    return hashlib.sha1(content.encode("utf-8")).hexdigest()


def _write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def _resolve_project_path(project_root: Path, path: Path) -> Path:
    return path if path.is_absolute() else project_root / path


def _project_root() -> Path:
    return Path(__file__).resolve().parents[1]


if __name__ == "__main__":
    main()
