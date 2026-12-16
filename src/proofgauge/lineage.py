from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import sys
from pathlib import Path
from types import ModuleType
from typing import Any


VERUS_ROOT = Path("data/frozen/verus/main_run")
VERUS_REPAIRS = VERUS_ROOT / "repairs/repair_results.json"
VERUS_PRIMARY = VERUS_ROOT / "analysis/primary_comparisons.json"
ROCQ_ROOT = Path("data/frozen/rocq")
ROCQ_CONFIG = ROCQ_ROOT / "events_complete240/rq2_event_config.json"
ROCQ_AUDIT = ROCQ_ROOT / "events_complete240/rq2_event_audit.json"
ROCQ_REPAIRS = ROCQ_ROOT / "repair_complete240/repair_results.json"
ROCQ_LABELS = ROCQ_ROOT / "analysis_complete240/pair_labels.json"
ROCQ_NESTED = ROCQ_ROOT / "analysis_complete240/primary_comparisons.json"
ROCQ_LINEAGE = ROCQ_ROOT / "raw_lineage_manifest.json"
FEATURE_VIEWS = Path("data/frozen/paper-results/features")

VERUS_METRICS = (
    "raw_changed_lines",
    "nontrivial_changed_lines",
    "contract_surface_changed_lines",
    "exec_body_changed_lines",
    "proof_adaptation_changed_lines",
    "scaffold_changed_lines",
    "proof_context_changed_lines",
    "unclassified_changed_lines",
)


def audit_verus_lineage(repo_root: Path) -> dict[str, Any]:
    from proofgauge_verus.analysis.repair_features import compute_repair_diff_burden

    repo_root = repo_root.resolve()
    repairs = _read_json(repo_root / VERUS_REPAIRS)["results"]
    primary_rows = {
        _verus_key(row): row
        for row in _read_json(repo_root / VERUS_PRIMARY)["rows"]
    }
    grouped: dict[tuple[str, str, str], dict[str, dict[str, Any]]] = {}
    trial_ids = set()
    duplicates: list[str] = []

    for record in repairs:
        if not record.get("input_path") or not record.get("final_path"):
            continue
        key = _verus_key(record)
        side = str(record["variant"])
        trial_id = str(record["trial_id"])
        if trial_id in trial_ids:
            duplicates.append(trial_id)
        trial_ids.add(trial_id)
        sides = grouped.setdefault(key, {})
        if side in sides:
            duplicates.append(f"{':'.join(key)}:{side}")
        sides[side] = record

    missing_files: list[str] = []
    metric_mismatches: list[str] = []
    rebuilt_rows: list[dict[str, Any]] = []
    endpoint_count = 0

    for key, sides in grouped.items():
        if "A" not in sides or "B" not in sides:
            duplicates.append(f"incomplete:{':'.join(key)}")
            continue
        task, pair_id, event_id = key
        rebuilt = {
            "task": task,
            "pair_id": pair_id,
            "event_id": event_id,
            "sides": {},
        }
        primary = primary_rows.get(key)
        for side in ("A", "B"):
            endpoint = sides[side]
            input_path = repo_root / endpoint["input_path"]
            changed_rel = endpoint.get("changed_path") or endpoint["input_path"]
            changed_path = repo_root / changed_rel
            final_path = repo_root / endpoint["final_path"]
            if not input_path.is_file() or not changed_path.is_file() or not final_path.is_file():
                missing_files.append(f"{endpoint['trial_id']}:{side}")
                continue

            metrics = compute_repair_diff_burden(
                changed_path.read_text(encoding="utf-8"),
                final_path.read_text(encoding="utf-8"),
            )
            endpoint_count += 1
            if primary is not None:
                suffix = side.lower()
                actual_ple = metrics["proof_adaptation_changed_lines"]
                expected_ple = primary[f"proof_adaptation_changed_lines_{suffix}"]
                expected_label = primary[f"label_score_{suffix}"]
                if actual_ple != expected_ple or actual_ple != expected_label:
                    metric_mismatches.append(
                        f"{endpoint['trial_id']}:{side}:ple:{actual_ple}!={expected_ple}/{expected_label}"
                    )
            rebuilt["sides"][side] = metrics
        if len(rebuilt["sides"]) == 2:
            rebuilt_rows.append(rebuilt)

    rebuilt_keys = {_verus_key(row) for row in rebuilt_rows}
    missing_primary = sorted(set(primary_rows) - rebuilt_keys)

    return {
        "ple_version": "unified",
        "rebuilt_comparisons": len(rebuilt_rows),
        "archived_comparisons": len(grouped),
        "repair_endpoints": endpoint_count,
        "missing_files": len(missing_files),
        "missing_primary_rows": len(missing_primary),
        "metric_mismatches": len(metric_mismatches),
        "conflicting_index_duplicates": len(duplicates),
        "details": {
            "missing_files": missing_files[:20],
            "missing_primary_rows": [list(item) for item in missing_primary[:20]],
            "metric_mismatches": metric_mismatches[:20],
            "conflicting_index_duplicates": duplicates[:20],
        },
        "rows": rebuilt_rows,
    }


def rebuild_rocq_labels(repo_root: Path) -> dict[str, Any]:
    from proofgauge_rocq.analysis.rq2_labels import RocqRQ2LabelAnalyzer, LabelAnalysisConfig

    repo_root = repo_root.resolve()
    return RocqRQ2LabelAnalyzer().analyze(
        LabelAnalysisConfig(
            config_path=repo_root / ROCQ_CONFIG,
            repair_results_path=repo_root / ROCQ_REPAIRS,
            audit_path=repo_root / ROCQ_AUDIT,
            output_dir=repo_root / "runs/lineage-rebuild/rocq-labels",
            tag="public-rebuild",
        )
    )


def audit_rocq_lineage(repo_root: Path) -> dict[str, Any]:
    repo_root = repo_root.resolve()
    raw_lineage = _read_json(repo_root / ROCQ_LINEAGE)
    raw_missing_files: list[str] = []
    raw_hash_mismatches: list[str] = []
    for event in raw_lineage["events"]:
        event_dir = repo_root / event["directory"]
        for name, expected_hash in event["sha256"].items():
            path = event_dir / name
            if not path.is_file():
                raw_missing_files.append(f"{event['event_id']}:{name}")
            elif _file_sha256(path) != expected_hash:
                raw_hash_mismatches.append(f"{event['event_id']}:{name}")
    for trial in raw_lineage["trials"]:
        trial_dir = repo_root / trial["trial_dir"]
        for name, hash_field in (
            ("changed.v", "changed_sha256"),
            ("repaired.v", "repaired_sha256"),
        ):
            path = trial_dir / name
            key = f"{trial['task_id']}:{trial['event_id']}:{trial['variant_id']}:{name}"
            if not path.is_file():
                raw_missing_files.append(key)
            elif _file_sha256(path) != trial[hash_field]:
                raw_hash_mismatches.append(key)

    rebuilt = rebuild_rocq_labels(repo_root)
    frozen = _read_json(repo_root / ROCQ_LABELS)

    rebuilt_trials = {_rocq_trial_key(row): _without_paths(row) for row in rebuilt["trial_rows"]}
    frozen_trials = {_rocq_trial_key(row): _without_paths(row) for row in frozen["trial_rows"]}
    common_trials = set(rebuilt_trials) & set(frozen_trials)
    trial_mismatches = [
        key for key in common_trials if rebuilt_trials[key] != frozen_trials[key]
    ]

    strategy_mismatches = 0
    for strategy, payload in frozen["strategies"].items():
        actual = rebuilt["strategies"].get(strategy, {})
        if (
            actual.get("labels") != payload["labels"]
            or actual.get("strict_rows") != payload["strict_rows"]
            or not _summary_equal(actual.get("summary"), payload["summary"])
        ):
            strategy_mismatches += 1

    feature_module = load_feature_module(repo_root)
    rebuilt_features = feature_module.build_rocq_v2(
        repo_root / ROCQ_NESTED,
        repo_root / ROCQ_LABELS,
    )
    frozen_features = _read_json(repo_root / FEATURE_VIEWS / "features_rocq.json")
    strict = rebuilt["strategies"]["survival_aware_proof_adaptation"]["strict_rows"]

    def label_key(row: dict[str, Any]) -> tuple[Any, ...]:
        return (
            row.get("task_id", row.get("task")),
            row["event_id"],
            row["label_score_a"],
            row["label_score_b"],
            row["label_a_better"],
        )

    strict_labels = {label_key(row) for row in strict}
    feature_labels = {label_key(row) for row in rebuilt_features["rows"]}
    rebuilt_feature_rows = {_feature_key(row): row for row in rebuilt_features["rows"]}
    frozen_feature_rows = {_feature_key(row): row for row in frozen_features["rows"]}
    common_features = set(rebuilt_feature_rows) & set(frozen_feature_rows)
    feature_mismatches = [
        key
        for key in common_features
        if rebuilt_feature_rows[key] != frozen_feature_rows[key]
    ]

    return {
        "repair_trials": len(rebuilt_trials),
        "frozen_repair_trials": len(frozen_trials),
        "missing_frozen_trials": len(set(rebuilt_trials) - set(frozen_trials)),
        "missing_rebuilt_trials": len(set(frozen_trials) - set(rebuilt_trials)),
        "trial_row_mismatches": len(trial_mismatches),
        "strategy_mismatches": strategy_mismatches,
        "primary_label_rows": len(strict),
        "primary_tasks": len({row["task_id"] for row in strict}),
        "primary_label_mismatches": len(strict_labels ^ feature_labels),
        "feature_rows": len(rebuilt_feature_rows),
        "frozen_feature_rows": len(frozen_feature_rows),
        "missing_frozen_feature_rows": len(set(rebuilt_feature_rows) - set(frozen_feature_rows)),
        "missing_rebuilt_feature_rows": len(set(frozen_feature_rows) - set(rebuilt_feature_rows)),
        "feature_row_mismatches": len(feature_mismatches),
        "missing_variant_or_changed_files": int(
            rebuilt_features["audit"]["missing_variant_or_changed_files"]
        ),
        "raw_lineage_missing_files": len(raw_missing_files),
        "raw_lineage_hash_mismatches": len(raw_hash_mismatches),
        "details": {
            "trial_row_mismatches": [list(key) for key in trial_mismatches[:20]],
            "feature_row_mismatches": [list(key) for key in feature_mismatches[:20]],
            "raw_lineage_missing_files": raw_missing_files[:20],
            "raw_lineage_hash_mismatches": raw_hash_mismatches[:20],
        },
        "rebuilt_labels": rebuilt,
        "rebuilt_features": rebuilt_features,
    }


def write_rebuild_outputs(repo_root: Path, output_dir: Path) -> dict[str, Any]:
    repo_root = repo_root.resolve()
    output_dir = output_dir.resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    verus = audit_verus_lineage(repo_root)
    rocq = audit_rocq_lineage(repo_root)

    _write_json(output_dir / "verus_ple_rebuild.json", {
        key: value for key, value in verus.items() if key != "details"
    })
    _write_json(output_dir / "rocq_label_rebuild.json", rocq.pop("rebuilt_labels"))
    _write_json(output_dir / "feature_v2_rocq_rebuild.json", rocq.pop("rebuilt_features"))
    summary = {"verus": _compact_audit(verus), "rocq": _compact_audit(rocq)}
    _write_json(output_dir / "summary.json", summary)
    return summary


def load_feature_module(repo_root: Path) -> ModuleType:
    path = repo_root / "tools/paper/build_feature_views.py"
    spec = importlib.util.spec_from_file_location("proofgauge_build_feature_views", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load feature extraction module: {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def _compact_audit(audit: dict[str, Any]) -> dict[str, Any]:
    return {key: value for key, value in audit.items() if key not in {"rows", "details"}}


def _without_paths(row: dict[str, Any]) -> dict[str, Any]:
    return {
        key: value
        for key, value in row.items()
        if key not in {"changed_path", "repaired_path", "variant_path"}
    }


def _verus_key(row: dict[str, Any]) -> tuple[str, str, str]:
    return str(row["task"]), str(row["pair_id"]), str(row["event_id"])


def _rocq_trial_key(row: dict[str, Any]) -> tuple[str, str, str]:
    return str(row["task_id"]), str(row["event_id"]), str(row["variant_id"])


def _feature_key(row: dict[str, Any]) -> tuple[str, str, str]:
    return (
        str(row["task"]),
        str(row["event_id"]),
        str(row["pair_id"]),
    )


def _summary_equal(actual: Any, expected: Any) -> bool:
    if isinstance(actual, dict) and isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(
            _summary_equal(actual[key], expected[key]) for key in actual
        )
    if isinstance(actual, list) and isinstance(expected, list):
        return len(actual) == len(expected) and all(
            _summary_equal(a, b) for a, b in zip(actual, expected)
        )
    if type(actual) in (int, float) and type(expected) in (int, float):
        return math.isclose(actual, expected, rel_tol=1e-12, abs_tol=1e-12)
    return actual == expected


def _file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_json(path: Path, value: Any) -> None:
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
