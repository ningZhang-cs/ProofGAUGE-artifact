from __future__ import annotations

import csv
import hashlib
import json
import math
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .lineage import audit_rocq_lineage, audit_verus_lineage, load_feature_module
from .config import load_config
from .recorded_results import budget_audit

RELEASE_ROOT = "data/frozen/proofgauge-v1"
MODEL_RESULTS = "data/frozen/paper-results/model-comparison"
UNCERTAINTY_RESULTS = "data/frozen/paper-results/selection-uncertainty"
FEATURE_VIEWS = "data/frozen/paper-results/features"
FEATURE_DIAGNOSTICS = "data/frozen/paper-results/feature-diagnostics"
AGENT_SELF_ESTIMATION = "data/frozen/paper-results/agent-self-estimation"
REPEATED_REPAIR = "data/frozen/paper-results/repeated-repair"
AGENT_SENSITIVITY = "data/frozen/paper-results/agent-sensitivity"
REAL_COMMIT_TRANSFER = "data/frozen/paper-results/real-commit-transfer"
FIGURE1_CASE = "data/frozen/proofgauge-v1/case-studies/figure1-commit-mask"
VERUS_PRIMARY = "data/frozen/verus/main_run"
VERUS_ANALYSIS_DATASET = "analysis/primary_comparisons.json"


@dataclass(frozen=True)
class CheckResult:
    name: str
    ok: bool
    expected: Any
    actual: Any
    detail: str = ""


def verify(repo_root: Path, *, tolerance: float = 1e-3) -> dict[str, Any]:
    repo_root = repo_root.resolve()
    checks: list[CheckResult] = []
    checks.extend(_check_primary_manifest(repo_root))
    checks.extend(_check_verus_pipeline(repo_root))
    checks.extend(_check_raw_repair_lineage(repo_root))
    checks.extend(_check_model_vs_cost(repo_root, tolerance=tolerance))
    checks.extend(_check_feature_diagnostics(repo_root, tolerance=tolerance))
    checks.extend(_check_agent_self_estimation(repo_root, tolerance=tolerance))
    checks.extend(_check_repeated_repair(repo_root, tolerance=tolerance))
    checks.extend(_check_agent_sensitivity(repo_root, tolerance=tolerance))
    checks.extend(_check_real_commit_transfer(repo_root, tolerance=tolerance))
    checks.extend(_check_repair_budget(repo_root))
    checks.extend(_check_uncertainty(repo_root, tolerance=tolerance))
    checks.extend(_check_figure1_case(repo_root))
    try:
        _check_execution_records(repo_root, checks)
    except (OSError, ValueError, KeyError, TypeError, ImportError) as exc:
        checks.append(CheckResult("execution_records", False, "readable inputs", str(exc)))
    failed = [check for check in checks if not check.ok]
    return {
        "ok": not failed,
        "scope": (
            "Frozen artifact consistency, using the unified PLE implementation. "
            "No model refitting or replay of verifier runs."
        ),
        "checks": [check.__dict__ for check in checks],
        "summary": {
            "total": len(checks),
            "passed": len(checks) - len(failed),
            "failed": len(failed),
        },
        "paths": {
            "model_vs_cost": MODEL_RESULTS,
            "uncertainty": UNCERTAINTY_RESULTS,
            "feature_diagnostics": FEATURE_DIAGNOSTICS,
            "agent_self_estimation": AGENT_SELF_ESTIMATION,
            "repeated_repair": REPEATED_REPAIR,
            "agent_sensitivity": AGENT_SENSITIVITY,
            "real_commit_transfer": REAL_COMMIT_TRANSFER,
            "figure1_case": FIGURE1_CASE,
            "verus_primary": VERUS_PRIMARY,
        },
    }


def _check_execution_records(root: Path, checks: list[CheckResult]) -> None:
    for arm, check_records in (("verus", _check_verus_records), ("rocq", _check_rocq_records)):
        config = load_config(root / f"configs/proofgauge-paper-{arm}.yaml")
        options = {stage.command: stage.options for stage in config.stages if stage.enabled}
        check_records(root, options, checks)
        budget = options["paper" if arm == "verus" else "rq2"]["repair_timeout"]
        checks.append(_equals(f"{arm}.attempt_budget", 300, budget))


def _check_verus_records(root, options, checks):
    from proofgauge_verus.analysis.repair_features import build_repair_dataset, _normalized_proof_hash

    verus = root / VERUS_PRIMARY
    v = options["paper"]
    primary = _read_json(verus / VERUS_ANALYSIS_DATASET)["rows"]
    pairs_path = verus / "pairs/pairs.json"
    repairs_path = verus / "repairs/repair_results.json"
    rebuilt = build_repair_dataset(repairs_path, pairs_path)
    checks.append(_equals("verus.default_label", "proof_adaptation_lines", rebuilt.audit["label_strategy"]))

    def key(row):
        return row["task"], row["pair_id"], row["event_id"]

    trials = _read_json(repairs_path)["results"]
    archived_trials = [x for x in trials if x.get("input_path") and x.get("final_path")]
    archived_sides: dict[tuple[str, str, str], set[str]] = defaultdict(set)
    for item in archived_trials:
        archived_sides[key(item)].add(str(item["variant"]))
    expected_keys = {k for k, sides in archived_sides.items() if sides == {"A", "B"}}
    checks.append(_equals("verus.archived_trials", len(archived_trials), rebuilt.audit["trial_rows"]))
    checks.append(_equals("verus.archived_pair_groups", len(expected_keys), rebuilt.audit["pair_event_groups"]))
    checks.append(_equals("verus.primary_comparisons", len(primary), len(rebuilt.rows)))

    archived = {key(row): row for row in rebuilt.rows}
    primary_keys = {key(row) for row in primary}
    checks.append(_equals("verus.missing_rebuilt_comparisons", 0, len(primary_keys - archived.keys())))
    checks.append(_equals("verus.unexpected_rebuilt_comparisons", 0, len(archived.keys() - primary_keys)))
    checks.append(_equals("verus.primary_matches_archived_repairs", True, all(
        key(row) in archived and row.items() <= archived[key(row)].items()
        for row in primary
    )))
    pools = defaultdict(set)
    distinct_sides = True
    for pair in _read_json(pairs_path)["pairs"]:
        hashes = {_normalized_proof_hash((root / pair[f"variant_{side}_path"]).read_text())
                  for side in "ab"}
        if len(hashes) != 2:
            distinct_sides = False
        pools[pair["task"]].update(hashes)
    largest = max(map(len, pools.values()), default=0)
    checks.append(_equals("verus.distinct_sides", True, distinct_sides))
    checks.append(_equals("verus.candidate_capacity", True,
                          max(v["samples"], v["min_unique_verified"]) >= largest
                          and v["candidate_budget"] >= max(v["samples"], v["min_unique_verified"])))
    max_pairs = v.get("max_pairs_per_task")
    checks.append(_equals("verus.pair_capacity", True, max_pairs is None or max_pairs >= math.comb(largest, 2)))


def _check_rocq_records(root, r, checks):
    from proofgauge_rocq.analysis.event_checks import precheck_summary

    rocq = root / "data/frozen/rocq"
    cfg = _read_json(rocq / "events_complete240/rq2_event_config.json")
    audit = _read_json(rocq / "events_complete240/rq2_event_audit.json")
    generated = _read_json(rocq / "rq1_agent/agent_variants.json")
    repaired = _read_json(rocq / "repair_complete240/repair_results.json")
    events = cfg["events"]
    pre = precheck_summary(events, cfg["variants"], audit["pre_repair_results"])
    counts = Counter(event["task_id"] for event in events)
    families = Counter((event["task_id"], event["change_type"]) for event in events)
    checks.append(_equals("rocq.balanced_events", True, len(families) == 4 * len(counts)
                          and all(n * 4 == r["rq2-events"]["events_per_task"] for n in families.values())))
    checks.extend([
        _equals("rocq.pre_repair_by_event", True, pre["passed"]),
        _equals("rocq.no_public_oracle_leaks", 0, len(audit["public_event_oracle_leaks"])),
        _equals("rocq.complete_tasks", r["rq2-events"]["target_complete_tasks"], len(counts)),
        _equals("rocq.events_per_task", [r["rq2-events"]["events_per_task"]], sorted(set(counts.values()))),
        _equals("rocq.samples", generated["samples"], r["rq1-agent"]["samples"]),
        _equals("rocq.generation_workers", generated["max_workers"], r["rq1-agent"]["workers"]),
        _equals("rocq.repair_workers", repaired["max_workers"], r["rq2"]["workers"]),
        _equals("rocq.recorded_verification", True, all(
            not item["repair_metrics"]["consistent_verified"] or (
                item["post_repair"]["success"] is True and not item["repair_metrics"]["oracle_exposed"]
                and item["repair_metrics"]["unsound_escape_count"] == 0
            ) for item in repaired["repairs"]
        )),
    ])


def _check_primary_manifest(repo_root: Path) -> list[CheckResult]:
    release_root = repo_root / RELEASE_ROOT
    manifest = _read_json(release_root / "manifest.json")
    primary = manifest["primary_benchmark"]
    return [
        _equals(
            "manifest.release_index.symlinks",
            0,
            sum(1 for path in release_root.rglob("*") if path.is_symlink()),
        ),
        _equals(
            "manifest.verus.primary_pair_event_comparisons",
            485,
            primary["verus"]["primary_pair_event_comparisons"],
        ),
        _equals(
            "manifest.rocq.primary_pair_event_comparisons",
            678,
            primary["rocq"]["primary_pair_event_comparisons"],
        ),
    ]


def _check_verus_pipeline(repo_root: Path) -> list[CheckResult]:
    verus = repo_root / VERUS_PRIMARY
    index = _read_csv(verus / "analysis/figure4_comparisons.csv")
    primary = load_feature_module(repo_root).build_verus_v2(verus / VERUS_ANALYSIS_DATASET)
    frozen = _read_json(repo_root / FEATURE_VIEWS / "features_verus.json")
    figure_rows = [
        row
        for row in _read_csv(repo_root / "data/frozen/paper-results/cost-sensitivity/rows.csv")
        if row["dataset"].startswith("verus")
    ]

    def identity(row):
        return row["task"], row["pair_id"], row["event_id"]

    indexed = {identity(row) for row in index}
    figure_keys = {identity(row) for row in figure_rows}
    repairs = _read_json(verus / "repairs/repair_results.json")["results"]
    repair_index = {
        (*identity(record), record["variant"])
        for record in repairs
        if record["result"].get("verified")
        and (record["result"].get("consistency_audit") or {}).get("passed")
    }
    endpoints = {(*identity(row), side) for row in primary["rows"] for side in ("A", "B")}
    scheme_counts = {"survival": 485, "pareto_artifact": 551, "pareto_artifact_plus_runtime": 630}
    return [
        _equals("verus.figure4.unique_comparisons", 876, len(indexed)),
        _equals("verus.figure4.duplicate_comparisons", 0, len(index) - len(indexed)),
        _equals("verus.figure4.index_mismatches", 0, len(indexed ^ figure_keys)),
        _equals(
            "verus.figure4.datasets",
            ["verus_unified"],
            sorted({r["dataset"] for r in figure_rows}),
        ),
        _equals(
            "verus.figure4.scheme_counts",
            sorted(scheme_counts.items()),
            sorted(Counter(r["scheme"] for r in figure_rows).items()),
        ),
        _equals("verus.primary.rows", 485, len(primary["rows"])),
        _equals("verus.primary.tasks", 207, len({row["task"] for row in primary["rows"]})),
        _equals("verus.primary.feature_rows_match", True, primary["rows"] == frozen["rows"]),
        _equals(
            "verus.primary.feature_views_match", True,
            all(primary[key] == frozen[key] for key in ("feature_names", "feature_views")),
        ),
        _equals(
            "verus.primary.missing_or_invalid_endpoints",
            0,
            len(endpoints - repair_index),
        ),
        _equals(
            "verus.sources.missing_event_dirs", 0, _missing_verus_event_dir_count(repo_root, verus)
        ),
        _equals(
            "public_data.local_macos_absolute_paths",
            0,
            _text_occurrences(repo_root / "data/frozen", "/Users/"),
        ),
        _equals(
            "public_data.local_linux_absolute_paths",
            0,
            _text_occurrences(repo_root / "data/frozen", "/home/"),
        ),
    ]


def _check_raw_repair_lineage(repo_root: Path) -> list[CheckResult]:
    try:
        verus = audit_verus_lineage(repo_root)
        rocq = audit_rocq_lineage(repo_root)
    except Exception as error:
        return [
            CheckResult(
                name="raw_repair_lineage.rebuild",
                ok=False,
                expected="successful end-to-end rebuild",
                actual=f"{type(error).__name__}: {error}",
            )
        ]

    expected = {
        "verus.rebuilt_comparisons": (908, verus["rebuilt_comparisons"]),
        "verus.archived_comparisons": (908, verus["archived_comparisons"]),
        "verus.repair_endpoints": (1816, verus["repair_endpoints"]),
        "verus.missing_files": (0, verus["missing_files"]),
        "verus.missing_primary_rows": (0, verus["missing_primary_rows"]),
        "verus.metric_mismatches": (0, verus["metric_mismatches"]),
        "verus.conflicting_index_duplicates": (0, verus["conflicting_index_duplicates"]),
        "rocq.repair_trials": (1920, rocq["repair_trials"]),
        "rocq.primary_label_rows": (678, rocq["primary_label_rows"]),
        "rocq.primary_tasks": (234, rocq["primary_tasks"]),
        "rocq.primary_label_mismatches": (0, rocq["primary_label_mismatches"]),
        "rocq.trial_row_mismatches": (0, rocq["trial_row_mismatches"]),
        "rocq.strategy_mismatches": (0, rocq["strategy_mismatches"]),
        "rocq.feature_rows": (678, rocq["feature_rows"]),
        "rocq.frozen_feature_rows": (678, rocq["frozen_feature_rows"]),
        "rocq.missing_frozen_feature_rows": (0, rocq["missing_frozen_feature_rows"]),
        "rocq.missing_rebuilt_feature_rows": (0, rocq["missing_rebuilt_feature_rows"]),
        "rocq.feature_row_mismatches": (0, rocq["feature_row_mismatches"]),
        "rocq.missing_variant_or_changed_files": (
            0,
            rocq["missing_variant_or_changed_files"],
        ),
        "rocq.raw_lineage_missing_files": (0, rocq["raw_lineage_missing_files"]),
        "rocq.raw_lineage_hash_mismatches": (0, rocq["raw_lineage_hash_mismatches"]),
    }
    return [
        _equals(f"raw_repair_lineage.{name}", wanted, actual)
        for name, (wanted, actual) in expected.items()
    ]


def _missing_verus_event_dir_count(repo_root: Path, verus_root: Path) -> int:
    missing = 0
    for path in [verus_root / "repairs/repair_results.json"]:
        data = _read_json(path)
        for record in data.get("results", []):
            event_dir = str(record.get("event_dir", ""))
            if event_dir and not (repo_root / event_dir).exists():
                missing += 1
    return missing


def _text_occurrences(path: Path, needle: str) -> int:
    if path.is_file():
        paths = [path]
    else:
        paths = list(path.rglob("*"))
    total = 0
    text_suffixes = {
        ".csv",
        ".diff",
        ".json",
        ".md",
        ".patch",
        ".py",
        ".rs",
        ".sh",
        ".toml",
        ".txt",
        ".v",
        ".yaml",
        ".yml",
    }
    for item in paths:
        if not item.is_file() or item.suffix not in text_suffixes:
            continue
        try:
            total += item.read_text(encoding="utf-8", errors="ignore").count(needle)
        except OSError:
            continue
    return total


def _check_feature_diagnostics(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    rows = _read_csv(
        repo_root / FEATURE_DIAGNOSTICS / "feature_view_unified_line_edit_learned_only_summary.csv"
    )
    expected = {
        ("Verus", "Size and layout"): {"AUC": 0.673, "Reg.": 0.408},
        ("Verus", "Proof scaffold"): {"AUC": 0.605, "Reg.": 0.354},
        ("Verus", "Event linkage"): {"AUC": 0.622, "Reg.": 0.363},
        ("Verus", "All proof features"): {"AUC": 0.683, "Reg.": 0.414},
        ("Verus", "All proof + event features"): {"AUC": 0.637, "Reg.": 0.466},
        ("Rocq", "Size and layout"): {"AUC": 0.722, "Reg.": 0.365},
        ("Rocq", "Proof scaffold"): {"AUC": 0.566, "Reg.": 0.230},
        ("Rocq", "Event linkage"): {"AUC": 0.484, "Reg.": 0.170},
        ("Rocq", "All proof features"): {"AUC": 0.677, "Reg.": 0.332},
        ("Rocq", "All proof + event features"): {"AUC": 0.680, "Reg.": 0.335},
    }
    checks: list[CheckResult] = []
    for (arm, view), fields in expected.items():
        row = _find(rows, Arm=arm, View=view)
        for field, value in fields.items():
            source_field = "AUC" if field == "AUC" else "Reg."
            checks.append(
                _close(
                    f"feature_diagnostics.{arm}.{view}.{field}",
                    value,
                    row[source_field],
                    tolerance,
                )
            )
    event_rows = _read_csv(repo_root / FEATURE_DIAGNOSTICS / "event_family_auc.csv")
    expected_events = {
        ("verus", "boundary-case-support"): 0.705,
        ("verus", "contract-evolution"): 0.579,
        ("verus", "exec-behavior-evolution"): 0.718,
        ("verus", "representation-refactoring"): 0.720,
        ("rocq", "boundary-case-support"): 0.733,
        ("rocq", "contract-evolution"): 0.767,
        ("rocq", "exec-behavior-evolution"): 0.688,
        ("rocq", "representation-refactoring"): 0.699,
    }
    for (arm, family), value in expected_events.items():
        row = _find(event_rows, arm=arm, family=family)
        checks.append(
            _close(
                f"feature_diagnostics.event_family_auc.{arm}.{family}",
                value,
                row["auc"],
                tolerance,
            )
        )
    return checks


def _check_agent_self_estimation(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    rows = _read_csv(repo_root / AGENT_SELF_ESTIMATION / "paper_table_v_agent_baseline.csv")
    expected = {
        ("verus", "Validated feature-view"): {
            "coverage": 1.0,
            "regret_recovery": 0.414,
            "accuracy": 0.656,
        },
        ("verus", "Direct agent"): {"coverage": 0.652, "regret_recovery": 0.542, "accuracy": 0.725},
        ("verus", "Minute estimate"): {
            "coverage": 0.654,
            "regret_recovery": 0.543,
            "accuracy": 0.726,
        },
        ("verus", "PLE-line estimate"): {
            "coverage": 0.654,
            "regret_recovery": 0.541,
            "accuracy": 0.726,
        },
        ("rocq", "Validated feature-view"): {
            "coverage": 1.0,
            "regret_recovery": 0.365,
            "accuracy": 0.658,
        },
        ("rocq", "Direct agent"): {"coverage": 0.419, "regret_recovery": 0.386, "accuracy": 0.803},
        ("rocq", "Minute estimate"): {
            "coverage": 0.413,
            "regret_recovery": 0.384,
            "accuracy": 0.796,
        },
        ("rocq", "PLE-line estimate"): {
            "coverage": 0.409,
            "regret_recovery": 0.382,
            "accuracy": 0.809,
        },
    }
    checks: list[CheckResult] = []
    for (arm, method), fields in expected.items():
        row = _find(rows, arm=arm, method=method)
        for field, value in fields.items():
            checks.append(
                _close(
                    f"agent_self_estimation.{arm}.{method}.{field}",
                    value,
                    row[field],
                    tolerance,
                )
            )
    return checks


def _check_repair_budget(repo_root: Path) -> list[CheckResult]:
    checks: list[CheckResult] = []
    data = repo_root / "data/frozen"
    results = data / "paper-results"
    budget_rows, summary = budget_audit(data)
    pairs = _read_csv(results / "primary_pairs_300s.csv")
    checks.append(_equals("repair_budget.primary_pairs", True, len(pairs) == len(budget_rows) and all(
        all(stored[k] == (str(v) if v is not None else "") for k, v in row.items())
        for row, stored in zip(budget_rows, pairs)
    )))
    saved = _read_csv(results / "repair_budget_300s.csv")
    for item in summary:
        retained = _find(saved, arm=item["arm"])
        for field, value in item.items():
            checks.append(_equals(f"repair_budget.{item['arm']}.{field}", str(value) if value is not None else "", retained[field]))
    return checks


def _check_model_vs_cost(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    base = repo_root / MODEL_RESULTS
    coverage = _read_csv(base / "endpoint_coverage.csv")
    metrics = _read_csv(base / "endpoint_model_metrics.csv")
    checks = [
        _equals(
            "model_vs_cost.verus.ple_rows",
            485,
            _coverage_row(coverage, "verus", "proof_local_edits")["non_tie_rows"],
        ),
        _equals(
            "model_vs_cost.rocq.ple_rows",
            678,
            _coverage_row(coverage, "rocq", "proof_local_edits")["non_tie_rows"],
        ),
    ]

    expected = {
        ("verus", "proof_local_edits", "random_expected"): {
            "mean_selected_cost": 12.735052,
            "auc": 0.5,
            "pairwise_choice_accuracy": 0.5,
        },
        ("verus", "proof_local_edits", "choose_fewer_proof_tokens"): {
            "mean_selected_cost": 11.484536,
            "auc": 0.681804,
            "pairwise_choice_accuracy": 0.661856,
        },
        ("verus", "proof_local_edits", "prob_random_forest"): {
            "mean_selected_cost": 11.460825,
            "auc": 0.683177,
            "pairwise_choice_accuracy": 0.656495,
        },
        ("verus", "proof_local_edits", "prob_extra_trees"): {
            "mean_selected_cost": 11.572371,
            "auc": 0.641313,
            "pairwise_choice_accuracy": 0.638557,
        },
        ("verus", "proof_local_edits", "reg_random_forest"): {
            "mean_selected_cost": 11.627010,
            "auc": 0.660863,
        },
        ("verus", "proof_local_edits", "reg_extra_trees"): {
            "mean_selected_cost": 11.969072,
            "auc": 0.615564,
        },
        ("rocq", "proof_local_edits", "random_expected"): {
            "mean_selected_cost": 11.074484,
            "auc": 0.5,
            "pairwise_choice_accuracy": 0.5,
        },
        ("rocq", "proof_local_edits", "choose_fewer_proof_tokens"): {
            "mean_selected_cost": 10.676991,
            "auc": 0.604347,
            "pairwise_choice_accuracy": 0.564897,
        },
        ("rocq", "proof_local_edits", "prob_random_forest"): {
            "mean_selected_cost": 10.402950,
            "auc": 0.710323,
            "pairwise_choice_accuracy": 0.647640,
        },
        ("rocq", "proof_local_edits", "reg_random_forest"): {
            "mean_selected_cost": 10.384956,
            "auc": 0.687312,
        },
    }
    for key, values in expected.items():
        row = _metric_row(metrics, *key)
        for field, value in values.items():
            checks.append(
                _close(f"model_vs_cost.{'.'.join(key)}.{field}", value, row[field], tolerance)
            )
    return checks


def _check_uncertainty(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    rows = _read_csv(repo_root / UNCERTAINTY_RESULTS / "table2_policy_cluster_bootstrap.csv")
    expected = {
        ("verus", "prob_random_forest"): {"cost": 11.460825, "auc": 0.684714},
        ("verus", "prob_extra_trees"): {"cost": 11.572371, "auc": 0.649968},
        ("verus", "choose_fewer_proof_tokens"): {"cost": 11.484536, "auc": 0.681804},
        ("rocq", "choose_fewer_proof_tokens"): {"cost": 10.676991, "auc": 0.604347},
        ("rocq", "prob_random_forest"): {"cost": 10.402950, "auc": 0.711634},
    }
    checks: list[CheckResult] = []
    for key, values in expected.items():
        row = _uncertainty_row(rows, *key)
        for field, value in values.items():
            checks.append(
                _close(f"uncertainty.{'.'.join(key)}.{field}", value, row[field], tolerance)
            )
    return checks


def reproduce_figure1(repo_root: Path) -> str:
    case = repo_root / FIGURE1_CASE
    main = repo_root / VERUS_PRIMARY
    example = _read_json(case / "analysis/analysis_row.json")
    identity = {k: example[k] for k in ("task", "pair_id", "event_id")}
    primary = _find(_read_json(main / VERUS_ANALYSIS_DATASET)["rows"], **identity)
    main_trials = _read_json(main / "repairs/repair_results.json")["results"]
    repairs = _read_json(case / "repair/repair_records.json")["results"]
    main_repairs = []
    for side in "AB":
        rec = _find(main_trials, variant=side, **identity)
        input_path = repo_root / str(rec["input_path"])
        changed_rel = str(rec.get("changed_path") or rec["input_path"])
        changed_path = repo_root / changed_rel
        final_path = repo_root / str(rec["final_path"])
        res = rec["result"]
        main_repairs.append({
            "variant": side,
            "input_path": rec["input_path"],
            "changed_path": changed_rel,
            "final_path": rec["final_path"],
            "input_sha256": _file_sha256(input_path),
            "changed_sha256": _file_sha256(changed_path),
            "final_sha256": _file_sha256(final_path),
            "verified": res.get("verified") is True,
            "consistency_verified": (res.get("consistency_audit") or {}).get("passed") is True,
        })
    event = _find(
        _read_json(main / "events/repair_event_index.json")["events"],
        task=example["task"],
        event_id=example["event_id"],
    )
    event_dir = repo_root / event["event_dir"]
    if _read_json(case / "event/event.json") != _read_json(event_dir / "event.json"):
        raise ValueError("Figure 1 and main analysis use different events")
    for name in ("base_task.rs", "changed_task.rs"):
        if _file_sha256(case / "event" / name) != _file_sha256(event_dir / name):
            raise ValueError(f"Event mismatch for {name}")

    lines = [
        f"{example['task']}  {example['pair_id']}",
        example["event_id"],
        "",
        "Run             Raw patch lines (A/B)    Unified PLE (A/B)",
    ]
    runs = (("Figure 1", example, repairs), ("Main analysis", primary, main_repairs))
    for name, row, records in runs:
        if sorted(r["variant"] for r in records) != ["A", "B"]:
            raise ValueError(f"Expected one saved repair per side for {name}")
        metrics = _figure1_repair_metrics(repo_root, records)
        for record in records:
            side = record["variant"]
            suffix = side.lower()
            if record["input_sha256"] != example[f"input_sha256_{suffix}"]:
                raise ValueError(f"{name} input mismatch for {side}")
            if not record["verified"] or not record["consistency_verified"]:
                raise ValueError(f"{name} missing successful verification or audit for {side}")
            if metrics[side]["proof_adaptation_changed_lines"] != row[f"label_score_{suffix}"]:
                raise ValueError(f"{name} PLE mismatch for {side}")
            if row is example:
                saved_raw = record["raw_changed_lines"]
                if metrics[side]["raw_changed_lines"] != saved_raw or (
                    saved_raw != row[f"raw_changed_lines_{suffix}"]
                ):
                    raise ValueError(f"{name} raw patch mismatch for {side}")
        raw = "/".join(str(metrics[s]["raw_changed_lines"]) for s in "AB")
        ple = "/".join(str(metrics[s]["proof_adaptation_changed_lines"]) for s in "AB")
        lines.append(f"{name:<16}{raw:<25}{ple}")
    lines.extend([
        "",
        "Same proof inputs and task change. All four repairs are recorded as verified.",
        "Counts recomputed from saved files. No agent or verifier was rerun.",
    ])
    return "\n".join(lines)


def _check_figure1_case(repo_root: Path) -> list[CheckResult]:
    case = repo_root / FIGURE1_CASE
    manifest = _read_json(case / "manifest.json")
    analysis_row = _read_json(case / "analysis/analysis_row.json")
    repair_records = _read_json(case / "repair/repair_records.json")["results"]
    repair_by_variant = {record["variant"]: record for record in repair_records}
    repair_metrics = _figure1_repair_metrics(repo_root, repair_records)

    required_files = [
        "manifest.json",
        "pair/pair.json",
        "pair/variant_a.rs",
        "pair/variant_b.rs",
        "event/event.json",
        "event/patch.diff",
        "repair/repair_records.json",
        "repair/repair_summary.csv",
        "repair/variant_a/input_variant.rs",
        "repair/variant_a/changed_variant.rs",
        "repair/variant_a/final.rs",
        "repair/variant_b/input_variant.rs",
        "repair/variant_b/changed_variant.rs",
        "repair/variant_b/final.rs",
        "analysis/analysis_row.json",
    ]

    checks: list[CheckResult] = [
        _equals("figure1_case.case_id", "figure1-commit-mask", manifest["case_id"]),
        _equals("figure1_case.task", "MA__commit_mask__impl__set", manifest["task"]),
        _equals(
            "figure1_case.event_id",
            "MA__commit_mask__impl__set__event_04",
            manifest["event_id"],
        ),
        _equals("figure1_case.event_type", "representation-refactoring", manifest["event_type"]),
        _equals(
            "figure1_case.repair_label", "codex-gpt61terra", manifest["repair_environment"]["label"]
        ),
        _equals("figure1_case.analysis_task", manifest["task"], analysis_row["task"]),
        _equals("figure1_case.analysis_event", manifest["event_id"], analysis_row["event_id"]),
        _equals("figure1_case.ple_cost_a", 0.0, analysis_row["proof_adaptation_changed_lines_a"]),
        _equals("figure1_case.ple_cost_b", 20.0, analysis_row["proof_adaptation_changed_lines_b"]),
        _equals("figure1_case.raw_patch_a", 0.0, analysis_row["raw_changed_lines_a"]),
        _equals("figure1_case.raw_patch_b", 21.0, analysis_row["raw_changed_lines_b"]),
        _equals("figure1_case.repair_record_count", 2, len(repair_records)),
        _equals("figure1_case.repair_variants", "A,B", ",".join(sorted(repair_by_variant))),
        _equals("figure1_case.repair_a_verified", True, repair_by_variant["A"]["verified"]),
        _equals("figure1_case.repair_b_verified", True, repair_by_variant["B"]["verified"]),
        _equals("figure1_case.repair_a_ple", 0, repair_by_variant["A"]["proof_local_edit_lines"]),
        _equals("figure1_case.repair_b_ple", 20, repair_by_variant["B"]["proof_local_edit_lines"]),
        _equals("figure1_case.recomputed_raw_a", 0, repair_metrics["A"]["raw_changed_lines"]),
        _equals("figure1_case.recomputed_raw_b", 21, repair_metrics["B"]["raw_changed_lines"]),
        _equals(
            "figure1_case.recomputed_ple_a",
            0,
            repair_metrics["A"]["proof_adaptation_changed_lines"],
        ),
        _equals(
            "figure1_case.recomputed_ple_b",
            20,
            repair_metrics["B"]["proof_adaptation_changed_lines"],
        ),
        _equals(
            "figure1_case.figure_patch_lines",
            {"variant_a": 0, "variant_b": 21},
            manifest["figure_patch_lines"],
        ),
    ]
    for relative in required_files:
        checks.append(
            _equals(f"figure1_case.file_exists.{relative}", True, (case / relative).exists())
        )
    return checks


def _check_repeated_repair(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    data = _read_json(repo_root / REPEATED_REPAIR / "repeated_repair_summary.json")
    expected = {
        ("verus", "ple"): (0.861, 0.859, 0.056),
        ("verus", "seconds"): (0.677, 0.693, 0.126),
        ("verus", "tokens"): (0.669, 0.730, 0.187),
        ("rocq", "ple"): (0.744, 0.750, 0.338),
        ("rocq", "seconds"): (0.688, 0.552, 0.119),
        ("rocq", "tokens"): (0.648, 0.599, 0.164),
    }
    checks: list[CheckResult] = []
    for arm in ("verus", "rocq"):
        arm_data = data["arms"][arm]
        checks.append(_equals(f"repeated_repair.{arm}.pairs", 32, arm_data["pairs"]))
        checks.append(_equals(f"repeated_repair.{arm}.repeats", 4, arm_data["repeats_found"]))
    for (arm, metric), (stab, rr, cv) in expected.items():
        m = data["arms"][arm]["metrics"][metric]
        checks.append(_close(f"repeated_repair.{arm}.{metric}.winner_agreement", stab, m["winner_agreement"], tolerance))
        checks.append(_close(f"repeated_repair.{arm}.{metric}.rerun_vs_rerun_agreement", rr, m["rerun_vs_rerun_agreement"], tolerance))
        checks.append(_close(f"repeated_repair.{arm}.{metric}.median_cv", cv, m["median_cv"], tolerance))
    return checks


def _check_agent_sensitivity(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    data = _read_json(repo_root / AGENT_SENSITIVITY / "agent_sensitivity_summary.json")
    expected = {
        ("agy-gemini-4-hydrogen-high", "verus"): (146, 125, 0.784, 0.747, 0.399),
        ("agy-gemini-4-hydrogen-high", "rocq"): (150, 119, 0.731, 0.692, 0.295),
        ("codex-gpt-6.2-sol-high", "verus"): (149, 124, 0.750, 0.660, 0.324),
        ("codex-gpt-6.2-sol-high", "rocq"): (149, 119, 0.739, 0.674, 0.496),
    }
    checks: list[CheckResult] = []
    for (runner, arm), (aud, nontied, agree, acc, rec) in expected.items():
        row = data["runners"][runner][arm]
        checks.extend([
            _equals(f"agent_sensitivity.{runner}.{arm}.audited_pairs", aud, row["audited_pairs"]),
            _equals(f"agent_sensitivity.{runner}.{arm}.non_tied_pairs", nontied, row["non_tied_pairs"]),
            _close(f"agent_sensitivity.{runner}.{arm}.direction_agreement", agree, row["direction_agreement"], tolerance),
            _close(f"agent_sensitivity.{runner}.{arm}.selector_accuracy", acc, row["selector_accuracy"], tolerance),
            _close(f"agent_sensitivity.{runner}.{arm}.regret_recovery", rec, row["regret_recovery"], tolerance),
        ])
    return checks


def _check_real_commit_transfer(repo_root: Path, *, tolerance: float) -> list[CheckResult]:
    data = _read_json(repo_root / REAL_COMMIT_TRANSFER / "real_commit_transfer_summary.json")
    return [
        _equals("real_commit_transfer.verus.strict_rows", 13, data["verus"]["strict"]["rows"]),
        _equals("real_commit_transfer.verus.strict_correct", 11, data["verus"]["strict"]["correct"]),
        _close("real_commit_transfer.verus.strict_accuracy", 0.846, data["verus"]["strict"]["accuracy"], tolerance),
        _close("real_commit_transfer.verus.strict_auc", 0.727, data["verus"]["strict"]["auc"], tolerance),
        _close("real_commit_transfer.verus.strict_recovery", 0.626, data["verus"]["strict"]["regret_recovery"], tolerance),
        _equals("real_commit_transfer.verus.fa_rows", 15, data["verus"]["failure_aware"]["rows"]),
        _equals("real_commit_transfer.verus.fa_correct", 13, data["verus"]["failure_aware"]["correct"]),
        _equals("real_commit_transfer.rocq.strict_rows", 7, data["rocq"]["strict"]["rows"]),
        _equals("real_commit_transfer.rocq.strict_correct", 5, data["rocq"]["strict"]["correct"]),
        _close("real_commit_transfer.rocq.strict_accuracy", 0.714, data["rocq"]["strict"]["accuracy"], tolerance),
        _close("real_commit_transfer.rocq.strict_auc", 1.000, data["rocq"]["strict"]["auc"], tolerance),
        _close("real_commit_transfer.rocq.strict_recovery", 0.860, data["rocq"]["strict"]["regret_recovery"], tolerance),
        _equals("real_commit_transfer.rocq.fa_rows", 8, data["rocq"]["failure_aware"]["rows"]),
        _equals("real_commit_transfer.rocq.fa_correct", 5, data["rocq"]["failure_aware"]["correct"]),
        _equals("real_commit_transfer.combined.strict_rows", 20, data["combined"]["strict"]["rows"]),
        _equals("real_commit_transfer.combined.strict_correct", 16, data["combined"]["strict"]["correct"]),
        _close("real_commit_transfer.combined.strict_accuracy", 0.800, data["combined"]["strict"]["accuracy"], tolerance),
        _close("real_commit_transfer.combined.strict_recovery", 0.671, data["combined"]["strict"]["regret_recovery"], tolerance),
        _equals("real_commit_transfer.combined.fa_rows", 23, data["combined"]["failure_aware"]["rows"]),
        _equals("real_commit_transfer.combined.fa_correct", 18, data["combined"]["failure_aware"]["correct"]),
    ]


def _figure1_repair_metrics(
    repo_root: Path,
    repair_records: list[dict[str, Any]],
) -> dict[str, dict[str, int]]:
    from proofgauge_verus.analysis.repair_features import compute_repair_diff_burden

    metrics: dict[str, dict[str, int]] = {}
    for record in repair_records:
        input_path = repo_root / str(record["input_path"])
        changed_rel = str(record.get("changed_path") or record["input_path"])
        changed_path = repo_root / changed_rel
        final_path = repo_root / str(record["final_path"])
        if _file_sha256(input_path) != record["input_sha256"]:
            raise ValueError(f"Figure 1 input hash mismatch: {record['variant']}")
        if record.get("changed_sha256") and _file_sha256(changed_path) != record["changed_sha256"]:
            raise ValueError(f"Figure 1 changed hash mismatch: {record['variant']}")
        if _file_sha256(final_path) != record["final_sha256"]:
            raise ValueError(f"Figure 1 final hash mismatch: {record['variant']}")
        metrics[str(record["variant"])] = compute_repair_diff_burden(
            changed_path.read_text(encoding="utf-8"),
            final_path.read_text(encoding="utf-8"),
        )
    return metrics


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as handle:
        return list(csv.DictReader(handle))


def _coverage_row(rows: list[dict[str, str]], arm: str, endpoint: str) -> dict[str, str]:
    return _find(rows, arm=arm, endpoint=endpoint)


def _metric_row(rows: list[dict[str, str]], arm: str, endpoint: str, model: str) -> dict[str, str]:
    return _find(rows, arm=arm, endpoint=endpoint, model=model)


def _uncertainty_row(rows: list[dict[str, str]], arm: str, policy: str) -> dict[str, str]:
    return _find(rows, arm=arm, policy=policy)


def _find(rows: list[dict[str, str]], **filters: str) -> dict[str, str]:
    for row in rows:
        if all(row.get(key) == value for key, value in filters.items()):
            return row
    raise KeyError(f"missing row with filters {filters}")


def _equals(name: str, expected: Any, actual: Any) -> CheckResult:
    ok = str(expected) == str(actual)
    return CheckResult(name=name, ok=ok, expected=expected, actual=actual)


def _close(name: str, expected: float, actual: Any, tolerance: float) -> CheckResult:
    actual_float = float(actual)
    ok = math.isclose(expected, actual_float, rel_tol=tolerance, abs_tol=tolerance)
    return CheckResult(name=name, ok=ok, expected=expected, actual=actual_float)
