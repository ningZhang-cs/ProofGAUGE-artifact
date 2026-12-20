from __future__ import annotations

import csv
import hashlib
import json
import re
import shutil
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofgauge_verus.analysis.code_analyzer import VerusCodeAnalyzer
from proofgauge_verus.analysis.code_differ import CodeChangeDiffer
from proofgauge_verus.analysis.spec_checker import SpecPreservationChecker
from proofgauge_verus.analysis.verus_runner import VerusRunner

DEFAULT_PAIR_DATASET = "datasets/maintainability-pairs-v1"
DEFAULT_VERUSAGE_SAMPLED_100 = "benchmarks/verusage-maintainability-sampled-100"


@dataclass(frozen=True)
class PairSource:
    pair_id: str
    low_path: Path
    high_path: Path
    source_result_path: Path | None = None
    source_result: dict[str, Any] | None = None
    source_kind: str = "posthoc_accepted"


def count_maintainability_metrics(
    content: str,
    *,
    verifier: dict[str, Any] | None = None,
) -> dict[str, Any]:
    proof = VerusCodeAnalyzer.count_proof_constructs(content).to_dict()
    loop = VerusCodeAnalyzer.count_loops(content)
    lines = content.splitlines()
    nonempty_lines = sum(1 for line in lines if line.strip())
    comment_lines = sum(1 for line in lines if line.strip().startswith("//"))

    counts = {
        "assert_count_precise": _count(r"\bassert\s*[(!({]", content),
        "assert_by_count": _count(r"\bassert\s*\([^;]*\)\s+by\b", content),
        "assume_count": _count(r"\bassume\s*[(!({]", content),
        "admit_count": _count(r"\badmit\s*[(!({]", content),
        "forall_count": _count(r"\bforall\s*\|", content),
        "exists_count": _count(r"\bexists\s*\|", content),
        "trigger_count": _count(r"#\s*\[\s*trigger\s*\]", content),
        "subrange_count": _count(r"\.subrange\s*\(", content),
        "take_count": _count(r"\.take\s*\(", content),
        "skip_count": _count(r"\.skip\s*\(", content),
        "extensional_eq_count": content.count("=~="),
        "reveal_count": _count(r"\breveal(?:_with_fuel)?\s*\(", content),
        "broadcast_use_count": _count(r"\bbroadcast\s+use\b", content),
        "calc_count": _count(r"\bcalc!\s*\{|\bcalc\s*\{", content),
        "choose_count": _count(r"\bchoose\s*\|", content),
        "nonlinear_arith_count": _count(r"\bnonlinear_arith\s*\(", content),
        "proof_block_count": _count(r"\bproof\s*\{", content),
        "by_block_count": _count(r"\bby\s*\{", content),
        "tracked_count": _count(r"\btracked\b", content),
        "opens_invariants_count": _count(r"\bopens_invariants\b", content),
        "external_body_count": _count(
            r"#\s*\[\s*verifier\s*(?:::|\()\s*external_body",
            content,
        ),
        "rlimit_attr_count": _count(r"#\s*\[\s*verifier\s*\(\s*rlimit\s*\(", content),
        "macro_rules_count": _count(r"\bmacro_rules!\s*", content),
        "trait_decl_count": _count(r"\b(?:pub\s+)?trait\s+\w+", content),
        "impl_count": _count(r"\bimpl(?:\s*<[^>]*>)?\s+", content),
    }
    proof_block_lengths = _proof_block_lengths(lines)

    total_lines = len(lines)
    exec_lines = int(proof["exec_lines"])
    proof_lines = int(proof["proof_lines"])
    proof_exec_ratio = _safe_ratio(proof_lines, exec_lines)
    proof_density = _safe_ratio(proof_lines, total_lines)

    proof_atom_count = (
        int(proof["invariant_count"])
        + counts["assert_count_precise"]
        + counts["assume_count"]
        + counts["admit_count"]
        + int(proof["proof_fn_count"])
        + counts["reveal_count"]
        + counts["broadcast_use_count"]
        + counts["calc_count"]
        + counts["forall_count"]
        + counts["exists_count"]
        + int(proof["ghost_var_count"])
    )
    proof_burden_score = (
        proof_lines
        + 2 * int(proof["invariant_count"])
        + 2 * counts["assert_count_precise"]
        + 3 * int(proof["proof_fn_count"])
        + counts["reveal_count"]
        + counts["broadcast_use_count"]
        + counts["calc_count"]
        + int(proof["ghost_var_count"])
    )
    smt_fragility_score = (
        3 * counts["forall_count"]
        + 3 * counts["exists_count"]
        + 4 * counts["trigger_count"]
        + 2 * counts["extensional_eq_count"]
        + counts["subrange_count"]
        + counts["take_count"]
        + counts["skip_count"]
        + 2 * counts["assert_by_count"]
        + 2 * counts["reveal_count"]
        + 2 * counts["broadcast_use_count"]
        + 3 * counts["nonlinear_arith_count"]
        + 2 * counts["choose_count"]
    )
    locality_proxy_score = (
        counts["proof_block_count"]
        + counts["by_block_count"]
        + int(proof["proof_fn_count"])
        + counts["reveal_count"]
        + counts["broadcast_use_count"]
    )
    dependency_proxy_score = (
        counts["external_body_count"]
        + counts["rlimit_attr_count"]
        + counts["macro_rules_count"]
        + int(proof["proof_fn_count"])
        + int(proof["lemma_call_count"])
    )
    unsound_escape_count = counts["assume_count"] + counts["admit_count"]

    result: dict[str, Any] = {
        "total_lines": total_lines,
        "nonempty_lines": nonempty_lines,
        "comment_lines": comment_lines,
        "proof_exec_ratio": proof_exec_ratio,
        "proof_density": proof_density,
        "proof_atom_count": proof_atom_count,
        "proof_burden_score": proof_burden_score,
        "smt_fragility_score": smt_fragility_score,
        "locality_proxy_score": locality_proxy_score,
        "dependency_proxy_score": dependency_proxy_score,
        "unsound_escape_count": unsound_escape_count,
        "loop_count": loop.loop_count,
        "max_loop_depth": loop.max_nesting_depth,
        "has_nested_loops": loop.has_nested_loops,
        "max_proof_block_lines": max(proof_block_lengths, default=0),
        "avg_proof_block_lines": (
            sum(proof_block_lengths) / len(proof_block_lengths)
            if proof_block_lengths
            else 0.0
        ),
        **proof,
        **counts,
    }

    if verifier:
        result.update({
            "verified": verifier.get("verified"),
            "verification_time_ms": verifier.get("verification_time_ms"),
            "smt_time_ms": verifier.get("smt_time_ms"),
            "rlimit_count": verifier.get("rlimit_count"),
        })

    return result


def compute_pair_metrics(pair: PairSource) -> dict[str, Any]:
    low_content = pair.low_path.read_text(encoding="utf-8")
    high_content = pair.high_path.read_text(encoding="utf-8")
    source = pair.source_result or {}

    low_verifier = _low_verifier_from_result(source)
    high_verifier = _high_verifier_from_result(source)
    low = count_maintainability_metrics(low_content, verifier=low_verifier)
    high = count_maintainability_metrics(high_content, verifier=high_verifier)
    deltas = _numeric_deltas(low, high)

    spec_result = SpecPreservationChecker.check(low_content, high_content)
    code_result = CodeChangeDiffer.diff(low_content, high_content)

    expected_improved = [
        "proof_lines",
        "proof_atom_count",
        "proof_burden_score",
        "smt_fragility_score",
        "locality_proxy_score",
        "verification_time_ms",
        "smt_time_ms",
        "rlimit_count",
    ]
    improved = {
        metric: deltas.get(metric) is not None and deltas[metric] < 0
        for metric in expected_improved
        if metric in deltas
    }

    return {
        "pair_id": pair.pair_id,
        "source_kind": pair.source_kind,
        "low_path": str(pair.low_path),
        "high_path": str(pair.high_path),
        "source_result_path": str(pair.source_result_path) if pair.source_result_path else None,
        "label": {
            "low": "less_maintainable",
            "high": "more_maintainable",
            "construction": pair.source_kind,
        },
        "preservation": {
            "spec_preserved": spec_result.preserved,
            "code_changed": code_result.changed,
            "change_type": code_result.change_type,
            "proof_only_change": code_result.change_type == "proof_only",
            "spec_changes": [change.to_dict() for change in spec_result.changes],
        },
        "known_experiment_result": {
            "accepted_improvement": source.get("accepted_improvement"),
            "baseline_verified": source.get("baseline_verified"),
            "high_verified": source.get("verified"),
            "baseline_verification_time_ms": source.get("baseline_verification_time_ms"),
            "baseline_smt_time_ms": source.get("baseline_smt_time_ms"),
            "baseline_rlimit_count": source.get("baseline_rlimit_count"),
            "high_verification_time_ms": source.get("verification_time_ms"),
            "high_smt_time_ms": source.get("smt_time_ms"),
            "high_rlimit_count": source.get("rlimit_count"),
            "proof_lines_delta": source.get("proof_lines_delta"),
            "verification_time_delta_ms": source.get("verification_time_delta_ms"),
            "smt_time_delta_ms": source.get("smt_time_delta_ms"),
            "rlimit_delta": source.get("rlimit_delta"),
        },
        "low": low,
        "high": high,
        "delta_high_minus_low": deltas,
        "improved": improved,
    }


def build_verusage_maintainability_sampled_100(
    source_root: Path,
    output_dir: Path,
    *,
    overwrite: bool = False,
) -> dict[str, Any]:
    tasks_jsonl = source_root / "tasks.jsonl"
    sampled_dir = source_root / "tasks-sampled-100"
    if not tasks_jsonl.is_file():
        raise FileNotFoundError(f"VeruSAGE tasks.jsonl not found: {tasks_jsonl}")
    if not sampled_dir.is_dir():
        raise FileNotFoundError(f"VeruSAGE sampled task dir not found: {sampled_dir}")

    if output_dir.exists():
        if not overwrite:
            raise FileExistsError(
                f"{output_dir} already exists. Pass overwrite=True to rebuild it."
            )
        shutil.rmtree(output_dir)

    entries_by_id = _load_verusage_entries(tasks_jsonl)
    selected: list[dict[str, Any]] = []
    missing: list[str] = []
    for sampled_path in sorted(sampled_dir.glob("*.rs")):
        task_id = sampled_path.stem
        entry = entries_by_id.get(task_id)
        if entry is None:
            missing.append(task_id)
            continue
        task_content, raw_task_source, sampled_link_target = _read_verusage_raw_task(
            source_root=source_root,
            sampled_path=sampled_path,
            entry=entry,
        )
        selected.append({
            **entry,
            "_sampled_task_path": sampled_path,
            "_sampled_task": task_content,
            "_raw_task_source": raw_task_source,
            "_sampled_link_target": sampled_link_target,
        })

    if missing:
        raise ValueError(
            "Official VeruSAGE sampled tasks missing from tasks.jsonl: "
            + ", ".join(missing[:5])
        )
    if not selected:
        raise ValueError("No VeruSAGE sampled tasks selected.")

    output_dir.mkdir(parents=True)
    ground_truth_dir = output_dir / "ground_truth"
    ground_truth_dir.mkdir()

    task_records: list[dict[str, Any]] = []
    for index, entry in enumerate(selected, start=1):
        project = str(entry["project"])
        task_id = str(entry["task_id"])
        benchmark_file = _benchmark_filename(index, 3, project, task_id)
        task_path = output_dir / benchmark_file
        ground_truth_path = ground_truth_dir / benchmark_file
        task_content = str(entry["_sampled_task"])
        ground_truth = str(entry["ground_truth"])
        task_path.write_text(task_content, encoding="utf-8")
        ground_truth_path.write_text(ground_truth, encoding="utf-8")

        task_records.append({
            "task_id": task_id,
            "project": project,
            "project_name": entry.get("project_name"),
            "module": entry.get("module"),
            "target_function": entry.get("target_function"),
            "benchmark_file": benchmark_file,
            "task_path": str(task_path),
            "ground_truth_path": str(ground_truth_path),
            "original_task_path": entry.get("file_path"),
            "sampled_task_path": str(entry["_sampled_task_path"]),
            "sampled_link_target": entry.get("_sampled_link_target"),
            "raw_task_source": entry.get("_raw_task_source"),
            "ground_truth_metrics": entry["_selection_metrics"],
            "sha1_task": _sha1_text(task_content),
            "sha1_ground_truth": _sha1_text(ground_truth),
        })

    project_counts: dict[str, int] = {}
    for record in task_records:
        project = str(record["project"])
        project_counts[project] = project_counts.get(project, 0) + 1

    manifest = {
        "name": output_dir.name,
        "status": "ACTIVE official VeruSAGE-Bench sampled-100 dataset for main maintainability experiments",
        "created_at": "2026-05-17",
        "description": (
            "Official 100-task VeruSAGE-Bench subset bundled with ProofGAUGE for "
            "proof maintainability experiments under verified program evolution."
        ),
        "source": {
            "kind": "VeruSAGE-Bench",
            "source_root": str(source_root),
            "tasks_jsonl": str(tasks_jsonl),
            "sampled_dir": str(sampled_dir),
            "selection_policy": (
                "Use the official VeruSAGE-Bench tasks-sampled-100 subset. "
                "Do not metric-filter tasks during dataset construction; metric "
                "analysis is performed after RQ1/RQ2 produce external labels."
            ),
            "source_quotas": None,
        },
        "quality_summary": {
            "total_tasks": len(task_records),
            "project_counts": project_counts,
            "avg_ground_truth_total_lines": _mean([
                record["ground_truth_metrics"]["total_lines"]
                for record in task_records
            ]),
            "avg_ground_truth_proof_lines": _mean([
                record["ground_truth_metrics"]["proof_lines"]
                for record in task_records
            ]),
            "avg_ground_truth_proof_burden_score": _mean([
                record["ground_truth_metrics"]["proof_burden_score"]
                for record in task_records
            ]),
            "avg_ground_truth_smt_fragility_score": _mean([
                record["ground_truth_metrics"]["smt_fragility_score"]
                for record in task_records
            ]),
            "avg_ground_truth_dependency_proxy_score": _mean([
                record["ground_truth_metrics"]["dependency_proxy_score"]
                for record in task_records
            ]),
            "raw_task_source_counts": _count_by_key(task_records, "raw_task_source"),
        },
        "research_protocol": {
            "RQ1": (
                "Run Baseline-Prove pass@k on official VeruSAGE sampled tasks "
                "and compare multiple verified variants per task."
            ),
            "RQ2": (
                "Construct high/low maintainability proof pairs non-circularly "
                "using blind preference, verifier robustness, and repair effort "
                "under realistic verified-program evolution events."
            ),
            "RQ3": (
                "Analyze which metrics predict external maintainability labels, "
                "especially beyond proof length: proof burden, SMT fragility, "
                "dependency structure, locality, SMT time, and RLimit."
            ),
        },
        "tasks": task_records,
    }
    _write_json(output_dir / "manifest.json", manifest)
    return manifest


def recompute_pair_dataset_metrics(
    dataset_dir: Path,
    *,
    verify: bool = False,
    verus_path: str | None = None,
    timeout: int = 90,
) -> dict[str, Any]:
    runner = VerusRunner(verus_path=verus_path, timeout=timeout) if verify else None
    metrics: list[dict[str, Any]] = []
    pairs_dir = dataset_dir / "pairs"
    for pair_dir in sorted(path for path in pairs_dir.iterdir() if path.is_dir()):
        low_path = pair_dir / "low.rs"
        high_path = pair_dir / "high.rs"
        if not low_path.exists() or not high_path.exists():
            continue
        source_result = None
        pair_json = pair_dir / "pair.json"
        if pair_json.exists():
            existing = _read_json(pair_json)
            source_result = _source_result_from_pair_json(existing)
        if runner:
            low_verus = runner.verify(str(low_path)).to_dict()
            high_verus = runner.verify(str(high_path)).to_dict()
            source_result = {
                "baseline_verified": low_verus.get("verified"),
                "verified": high_verus.get("verified"),
                "baseline_verification_time_ms": low_verus["timing"]["total_ms"],
                "baseline_smt_time_ms": low_verus["timing"]["smt_run_ms"],
                "baseline_rlimit_count": low_verus["timing"]["rlimit_count"],
                "verification_time_ms": high_verus["timing"]["total_ms"],
                "smt_time_ms": high_verus["timing"]["smt_run_ms"],
                "rlimit_count": high_verus["timing"]["rlimit_count"],
            }
        pair = PairSource(
            pair_id=pair_dir.name,
            low_path=low_path,
            high_path=high_path,
            source_result=source_result,
            source_kind="existing_pair_dataset",
        )
        pair_metrics = compute_pair_metrics(pair)
        metrics.append(pair_metrics)
        _write_json(pair_dir / "pair.json", pair_metrics)

    summary = _summarize_metrics(metrics)
    _write_json(dataset_dir / "metrics.json", {"pairs": metrics, "summary": summary})
    _write_metrics_csv(dataset_dir / "metrics.csv", metrics)
    return summary


def _summarize_metrics(metrics: list[dict[str, Any]]) -> dict[str, Any]:
    summary: dict[str, Any] = {"pair_count": len(metrics)}
    if not metrics:
        return summary

    tracked = [
        "proof_lines",
        "assert_count_precise",
        "invariant_count",
        "proof_atom_count",
        "proof_burden_score",
        "smt_fragility_score",
        "locality_proxy_score",
        "proof_exec_ratio",
        "verification_time_ms",
        "smt_time_ms",
        "rlimit_count",
    ]
    for key in tracked:
        deltas = [
            item["delta_high_minus_low"][key]
            for item in metrics
            if isinstance(item["delta_high_minus_low"].get(key), int | float)
        ]
        if not deltas:
            continue
        summary[f"{key}_mean_delta"] = sum(deltas) / len(deltas)
        summary[f"{key}_improved_count"] = sum(1 for delta in deltas if delta < 0)
        summary[f"{key}_worsened_count"] = sum(1 for delta in deltas if delta > 0)

    summary["spec_preserved_count"] = sum(
        1 for item in metrics if item["preservation"]["spec_preserved"]
    )
    summary["proof_only_change_count"] = sum(
        1 for item in metrics if item["preservation"]["proof_only_change"]
    )
    summary["both_known_verified_count"] = sum(
        1
        for item in metrics
        if item["known_experiment_result"].get("baseline_verified") is True
        and item["known_experiment_result"].get("high_verified") is True
    )
    return summary


def _load_verusage_entries(tasks_jsonl: Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    with tasks_jsonl.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, start=1):
            if not line.strip():
                continue
            entry = json.loads(line)
            for required in (
                "task_id",
                "project",
                "project_name",
                "module",
                "target_function",
                "task",
                "ground_truth",
            ):
                if required not in entry:
                    raise ValueError(
                        f"{tasks_jsonl}:{line_number} missing required field {required}"
                    )
            ground_truth = entry.get("ground_truth")
            if not isinstance(ground_truth, str) or not ground_truth.strip():
                continue
            task_id = str(entry["task_id"])
            entry["_selection_metrics"] = count_maintainability_metrics(ground_truth)
            entries[task_id] = entry
    return entries


def _read_verusage_raw_task(
    *,
    source_root: Path,
    sampled_path: Path,
    entry: dict[str, Any],
) -> tuple[str, str, str | None]:
    sampled_link_target = None
    if sampled_path.is_symlink():
        try:
            sampled_link_target = str(sampled_path.readlink())
        except OSError:
            sampled_link_target = "<unreadable>"

    for candidate, source_label in (
        (sampled_path, "tasks_sampled_100"),
        (source_root / "tasks" / sampled_path.name, "tasks_dir"),
    ):
        if not candidate.is_file():
            continue
        try:
            return candidate.read_text(encoding="utf-8"), source_label, sampled_link_target
        except OSError:
            continue

    task_text = entry.get("task")
    if isinstance(task_text, str) and task_text.strip():
        return task_text, "tasks_jsonl", sampled_link_target

    raise FileNotFoundError(
        "Could not read raw VeruSAGE sampled task from sampled dir, tasks dir, "
        f"or tasks.jsonl: {sampled_path.name}"
    )


def _safe_filename(value: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", value).strip("_") or "task"


def _benchmark_filename(
    index: int,
    index_width: int,
    *parts: str,
    max_stem_length: int = 180,
) -> str:
    raw_stem = "__".join(_safe_filename(part) for part in parts if part)
    if len(raw_stem) > max_stem_length:
        digest = hashlib.sha1(raw_stem.encode("utf-8")).hexdigest()[:10]
        raw_stem = f"{raw_stem[: max_stem_length - 11]}_{digest}"
    return f"{index:0{index_width}d}__{raw_stem}.rs"


def _sha1_text(content: str) -> str:
    return hashlib.sha1(content.encode("utf-8")).hexdigest()


def _mean(values: list[int | float]) -> float:
    return round(sum(values) / len(values), 2) if values else 0.0


def _count_by_key(records: list[dict[str, Any]], key: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for record in records:
        value = str(record.get(key, ""))
        counts[value] = counts.get(value, 0) + 1
    return counts


def _source_result_from_pair_json(existing: dict[str, Any]) -> dict[str, Any]:
    known = existing.get("known_experiment_result", {})
    low = existing.get("low", {})
    high = existing.get("high", {})
    return {
        "accepted_improvement": known.get("accepted_improvement"),
        "baseline_verified": known.get("baseline_verified", low.get("verified")),
        "verified": known.get("high_verified", high.get("verified")),
        "baseline_verification_time_ms": known.get(
            "baseline_verification_time_ms",
            low.get("verification_time_ms"),
        ),
        "baseline_smt_time_ms": known.get("baseline_smt_time_ms", low.get("smt_time_ms")),
        "baseline_rlimit_count": known.get("baseline_rlimit_count", low.get("rlimit_count")),
        "verification_time_ms": known.get(
            "high_verification_time_ms",
            high.get("verification_time_ms"),
        ),
        "smt_time_ms": known.get("high_smt_time_ms", high.get("smt_time_ms")),
        "rlimit_count": known.get("high_rlimit_count", high.get("rlimit_count")),
        "proof_lines_delta": known.get("proof_lines_delta"),
        "verification_time_delta_ms": known.get("verification_time_delta_ms"),
        "smt_time_delta_ms": known.get("smt_time_delta_ms"),
        "rlimit_delta": known.get("rlimit_delta"),
    }


def _write_metrics_csv(path: Path, metrics: list[dict[str, Any]]) -> None:
    columns = [
        "pair_id",
        "spec_preserved",
        "proof_only_change",
        "low_proof_lines",
        "high_proof_lines",
        "delta_proof_lines",
        "low_assert_count_precise",
        "high_assert_count_precise",
        "delta_assert_count_precise",
        "low_invariant_count",
        "high_invariant_count",
        "delta_invariant_count",
        "low_proof_burden_score",
        "high_proof_burden_score",
        "delta_proof_burden_score",
        "low_smt_fragility_score",
        "high_smt_fragility_score",
        "delta_smt_fragility_score",
        "low_verification_time_ms",
        "high_verification_time_ms",
        "delta_verification_time_ms",
        "low_smt_time_ms",
        "high_smt_time_ms",
        "delta_smt_time_ms",
        "low_rlimit_count",
        "high_rlimit_count",
        "delta_rlimit_count",
    ]
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=columns)
        writer.writeheader()
        for item in metrics:
            row = {
                "pair_id": item["pair_id"],
                "spec_preserved": item["preservation"]["spec_preserved"],
                "proof_only_change": item["preservation"]["proof_only_change"],
            }
            for key in [
                "proof_lines",
                "assert_count_precise",
                "invariant_count",
                "proof_burden_score",
                "smt_fragility_score",
                "verification_time_ms",
                "smt_time_ms",
                "rlimit_count",
            ]:
                row[f"low_{key}"] = item["low"].get(key)
                row[f"high_{key}"] = item["high"].get(key)
                row[f"delta_{key}"] = item["delta_high_minus_low"].get(key)
            writer.writerow(row)


def _numeric_deltas(low: dict[str, Any], high: dict[str, Any]) -> dict[str, Any]:
    deltas: dict[str, Any] = {}
    for key, low_value in low.items():
        high_value = high.get(key)
        if isinstance(low_value, bool) or isinstance(high_value, bool):
            continue
        if isinstance(low_value, int | float) and isinstance(high_value, int | float):
            deltas[key] = high_value - low_value
    return deltas


def _low_verifier_from_result(result: dict[str, Any]) -> dict[str, Any] | None:
    if not result:
        return None
    return {
        "verified": result.get("baseline_verified"),
        "verification_time_ms": result.get("baseline_verification_time_ms"),
        "smt_time_ms": result.get("baseline_smt_time_ms"),
        "rlimit_count": result.get("baseline_rlimit_count"),
    }


def _high_verifier_from_result(result: dict[str, Any]) -> dict[str, Any] | None:
    if not result:
        return None
    return {
        "verified": result.get("verified"),
        "verification_time_ms": result.get("verification_time_ms"),
        "smt_time_ms": result.get("smt_time_ms"),
        "rlimit_count": result.get("rlimit_count"),
    }


def _proof_block_lengths(lines: list[str]) -> list[int]:
    lengths: list[int] = []
    in_block = False
    depth = 0
    current = 0
    for line in lines:
        stripped = line.strip()
        if not in_block and re.search(r"\bproof\s*\{", stripped):
            in_block = True
            depth = stripped.count("{") - stripped.count("}")
            current = 1
            if depth <= 0:
                lengths.append(current)
                in_block = False
            continue
        if in_block:
            current += 1
            depth += stripped.count("{") - stripped.count("}")
            if depth <= 0:
                lengths.append(current)
                in_block = False
    return lengths


def _count(pattern: str, content: str) -> int:
    return len(re.findall(pattern, content, flags=re.MULTILINE | re.DOTALL))


def _safe_ratio(numerator: int | float, denominator: int | float) -> float:
    if denominator == 0:
        return 0.0
    return float(numerator) / float(denominator)


def _read_json(path: Path) -> dict[str, Any]:
    with path.open(encoding="utf-8") as f:
        data = json.load(f)
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path}")
    return data


def _write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
