from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from collections import defaultdict
from pathlib import Path

from sklearn.metrics import roc_auc_score

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data/frozen"
RESULTS = DATA / "paper-results"
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "engines/verus/src"))

from proofgauge.recorded_results import budget_audit
from proofgauge_verus.analysis.repair_features import compute_repair_diff_burden
from endpoint_model_comparison import (
    DEFAULT_VERUS_REPAIR_DIRS,
    ENDPOINTS,
    add_verus_endpoints,
    contrastive_matrix,
    evaluate_endpoint,
    model_suite,
    shorter_policy,
)


def key(row):
    return row["task"], row["pair_id"], row["event_id"]


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def records(path):
    with path.open(newline="", encoding="utf-8") as stream:
        yield from csv.DictReader(stream)


def write(path, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def figure4_sources():
    base = DATA / "verus/main_run"
    pairs = {r["pair_id"]: r for r in read(base / "pairs/pairs.json")["pairs"]}
    repair_rows = read(base / "repairs/repair_results.json")["results"]
    repairs = {(*key(r), r["variant"]) for r in repair_rows}
    sources = defaultdict(dict)
    for r in repair_rows:
        if r.get("input_path") and r.get("final_path"):
            sources[key(r)][r["variant"]] = r
    output = []
    for row in records(base / "analysis/figure4_comparisons.csv"):
        pair = pairs.get(row["pair_id"])
        files = sources.get(key(row), {})
        output.append({
            **row,
            "pair_available": bool(pair and pair["task"] == row["task"]),
            "both_repair_records": all((*key(row), side) in repairs for side in "AB"),
            "both_input_and_final_files": all(
                side in files and (ROOT / files[side][stage + "_path"]).is_file()
                for side in "AB" for stage in ("input", "final")
            ),
        })
    return output


def feature_usage():
    output = []
    for arm in ("verus", "rocq"):
        data = read(RESULTS / "features" / f"features_{arm}.json")
        for view, cols in data["feature_views"].items():
            matrix, names = contrastive_matrix(data["rows"], cols)
            for name, column in zip(names, matrix.T, strict=True):
                output.append({"arm": arm, "view": view, "column": name,
                               "in_model_matrix": True, "nonzero": int((column != 0).sum())})
            for name in data["audit"]["constant_or_missing_removed"][view]:
                output.append({"arm": arm, "view": view, "column": name,
                               "in_model_matrix": False,
                               "nonzero": sum(bool(r.get(name)) for r in data["rows"])})
    return output


def event_auc():
    """Compute Figure 7(c) event-family AUCs from the same 10x5 suite as Tables II–IV."""
    reference_models = (
        ("verus", "full_atomic_v2", "prob_random_forest"),
        ("rocq", "size_and_layout", "prob_logistic_l2"),
    )
    seed = 20260627
    ple_endpoint = [ep for ep in ENDPOINTS if ep.name == "proof_local_edits"][0]
    suite = {spec.name: spec for spec in model_suite(seed)}
    out = []
    for arm, view, model_name in reference_models:
        ds = read(RESULTS / "features" / f"features_{arm}.json")
        rows = []
        for r in ds["rows"]:
            rr = dict(r)
            rr["endpoint_cost_a"] = float(r["label_score_a"])
            rr["endpoint_cost_b"] = float(r["label_score_b"])
            rr["proof_tokens_a"] = 0.0
            rr["proof_tokens_b"] = 0.0
            rows.append(rr)
        res = evaluate_endpoint(
            arm=arm,
            endpoint=ple_endpoint,
            dataset=ds,
            rows=rows,
            view=view,
            models=[suite[model_name]],
            repeats=10,
            folds=5,
            seed=seed,
        )
        preds = [p for p in res["predictions"] if p["model"] == model_name]
        groups = defaultdict(list)
        for p in preds:
            groups[p["event_type"]].append(p)
        for family, group in sorted(groups.items()):
            out.append({
                "arm": arm,
                "view": view,
                "model": model_name,
                "family": family,
                "held_out_predictions": len(group),
                "source": "endpoint_model_comparison_10x5_seed20260627",
                "auc": roc_auc_score(
                    [int(p["label_a_better"]) for p in group],
                    [float(p["score"]) for p in group],
                ),
            })
    return out


def agent_scores():
    rows = list(records(RESULTS / "agent-self-estimation/agent_estimates.csv"))
    output = []
    for arm in ("verus", "rocq"):
        group = [r for r in rows if r["arm"] == arm]
        n = len(group)
        for method in ("agent_choice", "agent_minutes", "agent_lines"):
            column = method + "_prediction"
            called = [r for r in group if r[column] in ("0", "1")]
            correct = sum(r[column] == r["label_a_better"] for r in called)
            random = oracle = chosen = 0.0
            for r in group:
                a, b = float(r["label_score_a"]), float(r["label_score_b"])
                random += (a + b) / 2
                oracle += min(a, b)
                chosen += {"1": a, "0": b}.get(r[column], (a + b) / 2)
            output.append({
                "arm": arm, "method": method, "n": n, "called": len(called),
                "correct_called": correct, "coverage": len(called) / n,
                "accuracy_called": correct / len(called),
                "accuracy_random_fallback": (correct + 0.5 * (n - len(called))) / n,
                "recovery_random_fallback": (random - chosen) / (random - oracle),
            })
    return output


def primary_ple():
    base = DATA / "verus/main_run"
    primary = read(base / "analysis/primary_comparisons.json")["rows"]
    source = defaultdict(dict)
    for r in read(base / "repairs/repair_results.json")["results"]:
        if r.get("input_path") and r.get("final_path"):
            source[key(r)][r["variant"]] = r
    output = []
    for row in primary:
        result = {k: row[k] for k in ("task", "pair_id", "event_id")}
        for side in "AB":
            files = source[key(row)][side]
            before_rel = files.get("changed_path") or files["input_path"]
            before = (ROOT / before_rel).read_text(encoding="utf-8")
            after = (ROOT / files["final_path"]).read_text(encoding="utf-8")
            metrics = compute_repair_diff_burden(before, after)
            result[f"ple_{side}"] = metrics["proof_adaptation_changed_lines"]
            if result[f"ple_{side}"] != row[f"label_score_{side.lower()}"]:
                raise ValueError(f"PLE mismatch: {key(row)} {side}")
        output.append(result)
    return output


def fixed_greedy(ple):
    rows = read(RESULTS / "features/features_verus.json")["rows"]
    add_verus_endpoints(rows, repair_dirs=DEFAULT_VERUS_REPAIR_DIRS)
    costs = {key(r): r for r in ple}
    if len(rows) != len(costs) or {key(r) for r in rows} != costs.keys():
        raise ValueError("Primary rows and Verus feature IDs differ.")
    if not all(math.isfinite(r["proof_tokens_" + side]) for r in rows for side in "ab"):
        raise ValueError("Missing Greedy proof lengths.")
    selected = oracle = random = correct = 0
    for i, row in enumerate(rows):
        choose_a, _ = shorter_policy(row, i)
        pair = costs[key(row)]
        a, b = pair["ple_A"], pair["ple_B"]
        selected += a if choose_a else b
        oracle += min(a, b)
        random += (a + b) / 2
        correct += 0.5 if a == b else int(choose_a == (a < b))
    n = len(rows)
    return [{"fixed_rows": n, "selected": selected / n, "random": random / n,
             "oracle": oracle / n, "accuracy": correct / n,
             "recovery": (random - selected) / (random - oracle)}]


def main():
    parser = argparse.ArgumentParser(description="Audit retained rows without model fitting or agents.")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "runs/paper-audit")
    target = parser.parse_args().output_dir
    target.mkdir(parents=True, exist_ok=True)
    ple = primary_ple()
    budget_rows, budget_summary = budget_audit(DATA)
    for name, compute in [
        ("figure4_sources", figure4_sources),
        ("feature_usage", feature_usage), ("figure7c", event_auc), ("table_v", agent_scores),
        ("repair_budget_300s", lambda: budget_summary),
        ("primary_pairs_300s", lambda: budget_rows),
        ("verus_primary_ple", lambda: ple),
        ("greedy_fixed_primary", lambda: fixed_greedy(ple)),
    ]:
        rows = compute()
        write(target / f"{name}.csv", rows)
        print(f"{name}: {len(rows)} rows")


if __name__ == "__main__":
    main()
