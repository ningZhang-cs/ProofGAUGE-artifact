#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from proofgauge_verus.analysis.experiment_audit import ProofEscapeAuditor


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Keep only verified RQ1 variants that introduce no new escape hatch."
    )
    parser.add_argument("--variants-path", type=Path, required=True)
    parser.add_argument("--dataset-dir", type=Path, required=True)
    parser.add_argument("--output-path", type=Path, required=True)
    parser.add_argument("--summary-path", type=Path, default=None)
    parser.add_argument("--csv-path", type=Path, default=None)
    parser.add_argument(
        "--pair-tasks-path",
        type=Path,
        default=None,
        help="Optional rq2 pairs.json; when provided, keep only paired tasks.",
    )
    args = parser.parse_args()

    payload = _read_json(args.variants_path)
    pair_tasks = _read_pair_tasks(args.pair_tasks_path) if args.pair_tasks_path else None
    auditor = ProofEscapeAuditor()

    clean: list[dict[str, Any]] = []
    excluded: list[dict[str, Any]] = []
    missing: list[str] = []
    for variant in payload.get("variants", []):
        if pair_tasks is not None and str(variant.get("task")) not in pair_tasks:
            continue
        reason = _exclusion_reason(
            variant=variant,
            dataset_dir=args.dataset_dir,
            auditor=auditor,
            excluded=excluded,
            missing=missing,
        )
        if reason is None:
            clean.append(variant)

    summary = _summarize(
        clean=clean,
        excluded=excluded,
        missing=missing,
        variants_payload=payload,
        variants_path=args.variants_path,
        dataset_dir=args.dataset_dir,
        output_path=args.output_path,
        pair_tasks=pair_tasks,
        pair_tasks_path=args.pair_tasks_path,
    )
    output_payload = {
        **payload,
        "variants": clean,
        "summary": summary,
        "filter": {
            "name": "verified_no_new_escape_hatch",
            "description": (
                "Keep verified variants with no newly introduced assume/admit/todo/"
                "unimplemented/assert(false)/external_body markers relative to the raw task."
            ),
            "source_variants_path": str(args.variants_path),
            "dataset_dir": str(args.dataset_dir),
            "pair_tasks_path": str(args.pair_tasks_path) if args.pair_tasks_path else None,
        },
    }
    _write_json(args.output_path, output_payload)
    if args.summary_path:
        _write_json(args.summary_path, summary)
    if args.csv_path:
        _write_csv(args.csv_path, clean)
    print(json.dumps(_compact_summary(summary), indent=2))


def _exclusion_reason(
    *,
    variant: dict[str, Any],
    dataset_dir: Path,
    auditor: ProofEscapeAuditor,
    excluded: list[dict[str, Any]],
    missing: list[str],
) -> str | None:
    if not variant.get("verified"):
        return "not_verified"
    task = str(variant.get("task"))
    base = dataset_dir / f"{task}.rs"
    final = Path(str(variant.get("final_path", "")))
    if not base.is_file() or not final.is_file():
        missing.append(task)
        return "missing_base_or_final"
    audit = auditor.audit(
        base_text=base.read_text(encoding="utf-8", errors="ignore"),
        candidate_text=final.read_text(encoding="utf-8", errors="ignore"),
        candidate_label=str(variant.get("variant_id")),
    )
    new_count = int(audit.metrics.get("new_escape_marker_count", 0))
    if new_count:
        excluded.append(
            {
                "variant_id": variant.get("variant_id"),
                "task": task,
                "reason": "new_escape_hatch",
                "issues": audit.issues,
                "new_escape_counts": audit.metrics.get("new_escape_counts", {}),
                "final_path": variant.get("final_path"),
            }
        )
        return "new_escape_hatch"
    return None


def _summarize(
    *,
    clean: list[dict[str, Any]],
    excluded: list[dict[str, Any]],
    missing: list[str],
    variants_payload: dict[str, Any],
    variants_path: Path,
    dataset_dir: Path,
    output_path: Path,
    pair_tasks: set[str] | None,
    pair_tasks_path: Path | None,
) -> dict[str, Any]:
    by_task: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for variant in clean:
        by_task[str(variant["task"])].append(variant)

    pair_count_max1 = 0
    pair_count_all = 0
    identical_only = 0
    project_stats: dict[str, dict[str, int]] = defaultdict(
        lambda: {
            "tasks_with_clean_verified_variant": 0,
            "tasks_with_two_or_more_clean_verified_variants": 0,
            "tasks_with_nonidentical_clean_pair": 0,
            "clean_nonidentical_pairs_all": 0,
        }
    )
    verified_count_dist: Counter[int] = Counter()
    unique_hash_dist: Counter[int] = Counter()
    task_summaries: list[dict[str, Any]] = []
    for task, items in sorted(by_task.items()):
        verified_count_dist[len(items)] += 1
        hashes = [_file_hash(Path(str(item["final_path"]))) for item in items]
        unique_hash_count = len(set(hashes))
        unique_hash_dist[unique_hash_count] += 1
        nonidentical = sum(
            1
            for left, right in itertools.combinations(
                sorted(items, key=lambda item: str(item["variant_id"])), 2
            )
            if _file_hash(Path(str(left["final_path"])))
            != _file_hash(Path(str(right["final_path"])))
        )
        if nonidentical:
            pair_count_max1 += 1
            pair_count_all += nonidentical
        elif len(items) >= 2:
            identical_only += 1
        project = task.split("__", 1)[0]
        project_stats[project]["tasks_with_clean_verified_variant"] += 1
        if len(items) >= 2:
            project_stats[project]["tasks_with_two_or_more_clean_verified_variants"] += 1
        if nonidentical:
            project_stats[project]["tasks_with_nonidentical_clean_pair"] += 1
            project_stats[project]["clean_nonidentical_pairs_all"] += nonidentical
        task_summaries.append(
            {
                "task": task,
                "clean_verified_variants": len(items),
                "unique_clean_proof_hashes": unique_hash_count,
                "nonidentical_clean_pairs": nonidentical,
            }
        )

    excluded_counts: Counter[str] = Counter()
    for item in excluded:
        for name, count in item.get("new_escape_counts", {}).items():
            excluded_counts[str(name)] += int(count)

    summary: dict[str, Any] = {
        "source_variants_path": str(variants_path),
        "dataset_dir": str(dataset_dir),
        "output_path": str(output_path),
        "raw_total_variants": len(variants_payload.get("variants", [])),
        "raw_verified_variants": sum(
            1 for variant in variants_payload.get("variants", []) if variant.get("verified")
        ),
        "clean_verified_variants": len(clean),
        "excluded_new_escape_variants": len(excluded),
        "missing_base_or_final": len(set(missing)),
        "tasks_with_clean_verified_variant": len(by_task),
        "tasks_with_two_or_more_clean_verified_variants": sum(
            1 for items in by_task.values() if len(items) >= 2
        ),
        "tasks_with_nonidentical_clean_pair": pair_count_max1,
        "clean_nonidentical_pairs_max_one_per_task": pair_count_max1,
        "clean_nonidentical_pairs_all": pair_count_all,
        "tasks_with_two_clean_verified_but_identical_only": identical_only,
        "verified_count_distribution": dict(sorted(verified_count_dist.items())),
        "unique_proof_hash_count_distribution": dict(sorted(unique_hash_dist.items())),
        "excluded_new_escape_counts": dict(sorted(excluded_counts.items())),
        "project_stats": dict(sorted(project_stats.items())),
        "task_summaries": task_summaries,
        "excluded_examples": excluded[:30],
    }
    if pair_tasks is not None:
        summary["filtered_for_rq2_tasks"] = len(pair_tasks)
        summary["filtered_variant_count"] = len(clean)
        summary["source_pairs_path"] = str(pair_tasks_path)
    return summary


def _read_pair_tasks(path: Path) -> set[str]:
    payload = _read_json(path)
    return {str(pair["task"]) for pair in payload.get("pairs", []) if pair.get("task")}


def _write_csv(path: Path, variants: list[dict[str, Any]]) -> None:
    fieldnames = [
        "variant_id",
        "task",
        "source_result_dir",
        "final_path",
        "total_time_seconds",
        "cost_usd",
        "total_tokens",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        for variant in variants:
            writer.writerow({key: variant.get(key, "") for key in fieldnames})


def _compact_summary(summary: dict[str, Any]) -> dict[str, Any]:
    hidden = {"task_summaries", "excluded_examples", "project_stats"}
    return {key: value for key, value in summary.items() if key not in hidden}


def _file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
