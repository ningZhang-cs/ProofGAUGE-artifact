from __future__ import annotations

import argparse
import csv
import json
import math
import statistics
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import accuracy_score, roc_auc_score
from sklearn.preprocessing import StandardScaler


VERIFIER_COSTS = {
    "delta_pre_verification_time_ms", "delta_pre_smt_time_ms", "delta_pre_rlimit_count",
}


def sensitivity_features(rows: list[dict[str, Any]], *, submitted: bool = False) -> list[str]:
    return sorted(
        {
            key
            for row in rows
            for key, value in row.items()
            if key.startswith("delta_")
            and (submitted or key not in VERIFIER_COSTS)
            and isinstance(value, (int, float))
            and not math.isnan(float(value))
        }
    )


def evaluate_rows(
    rows: list[dict[str, Any]], *, submitted: bool = False, model_kind: str = "rf"
) -> dict[str, Any]:
    if len(rows) < 20:
        return {"rows": len(rows), "error": "too_few_rows"}
    feature_names = sensitivity_features(rows, submitted=submitted)
    if not feature_names:
        return {"rows": len(rows), "error": "no_features"}
    x = np.array(
        [[float(row.get(name, 0.0) or 0.0) for name in feature_names] for row in rows], dtype=float
    )
    y = np.array([int(row["label_a_better"]) for row in rows], dtype=int)
    tasks = [str(row["task"]) for row in rows]
    folds = grouped_repeated_folds(tasks, repeats=5, n_folds=5)
    y_true, y_pred, y_score = [], [], []
    fold_accuracy = []
    fold_auc = []
    for idx, (train_idx, test_idx) in enumerate(folds):
        if len(set(y[train_idx])) < 2 or len(test_idx) == 0:
            continue
        if model_kind == "rf":
            model = RandomForestClassifier(
                n_estimators=200,
                max_depth=8,
                min_samples_leaf=4,
                class_weight="balanced",
                random_state=20260617 + idx,
                n_jobs=-1,
            )
            model.fit(x[train_idx], y[train_idx])
            prob = model.predict_proba(x[test_idx])[:, 1]
        else:
            scaler = StandardScaler()
            x_train = scaler.fit_transform(x[train_idx])
            x_test = scaler.transform(x[test_idx])
            model = LogisticRegression(
                C=1.0,
                solver="liblinear",
                class_weight="balanced",
                max_iter=2000,
            )
            model.fit(x_train, y[train_idx])
            prob = model.predict_proba(x_test)[:, 1]
        pred = (prob >= 0.5).astype(int)
        y_test = y[test_idx]
        fold_accuracy.append(float(accuracy_score(y_test, pred)))
        if len(set(y_test.tolist())) == 2:
            fold_auc.append(float(roc_auc_score(y_test, prob)))
        y_true.extend(y_test.tolist())
        y_pred.extend(pred.tolist())
        y_score.extend(prob.tolist())
    majority = max(float(np.mean(y)), 1 - float(np.mean(y)))
    auc = roc_auc_score(y_true, y_score) if len(set(y_true)) == 2 else None
    return {
        "rows": len(rows),
        "tasks": len(set(tasks)),
        "features": len(feature_names),
        "positive": int(sum(y)),
        "negative": int(len(y) - sum(y)),
        "majority": majority,
        "task_heldout_accuracy": float(accuracy_score(y_true, y_pred)) if y_true else None,
        "task_heldout_auc": float(auc) if auc is not None else None,
        "fold_accuracy_mean": mean(fold_accuracy),
        "fold_accuracy_std": std(fold_accuracy),
        "fold_accuracy_ci95": bootstrap_ci(fold_accuracy),
        "fold_auc_mean": mean(fold_auc),
        "fold_auc_std": std(fold_auc),
        "fold_auc_ci95": bootstrap_ci(fold_auc),
        "evaluated_predictions": len(y_true),
        "event_type_counts": dict(Counter(str(row.get("event_type")) for row in rows)),
        "label_reasons": dict(Counter(str(row.get("label_reason")) for row in rows)),
    }


def grouped_repeated_folds(
    tasks: list[str], repeats: int, n_folds: int
) -> list[tuple[np.ndarray, np.ndarray]]:
    unique = sorted(set(tasks))
    if len(unique) < 2:
        return []
    n_folds = min(n_folds, len(unique))
    task_to_indices = defaultdict(list)
    for i, task in enumerate(tasks):
        task_to_indices[task].append(i)
    folds = []
    rng = np.random.default_rng(20260617)
    for _ in range(repeats):
        shuffled = unique[:]
        rng.shuffle(shuffled)
        buckets = [[] for _ in range(n_folds)]
        for i, task in enumerate(shuffled):
            buckets[i % n_folds].append(task)
        for bucket in buckets:
            test_set = set(bucket)
            train_idx = [i for i, task in enumerate(tasks) if task not in test_set]
            test_idx = [i for i, task in enumerate(tasks) if task in test_set]
            folds.append((np.array(train_idx), np.array(test_idx)))
    return folds


def mean(values: list[float]) -> float | None:
    return float(statistics.mean(values)) if values else None


def std(values: list[float]) -> float | None:
    return float(statistics.pstdev(values)) if len(values) >= 2 else None


def bootstrap_ci(
    values: list[float], *, seed: int = 20260617, samples: int = 5000
) -> list[float] | None:
    if not values:
        return None
    if len(values) == 1:
        return [float(values[0]), float(values[0])]
    rng = np.random.default_rng(seed)
    arr = np.array(values, dtype=float)
    means = []
    for _ in range(samples):
        means.append(float(np.mean(rng.choice(arr, size=len(arr), replace=True))))
    lo, hi = np.percentile(means, [2.5, 97.5])
    return [float(lo), float(hi)]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Figure 4 clean sensitivity analysis using 5x5 grouped, class-balanced RandomForest (zero verifier-cost features)."
    )
    parser.add_argument("--model", choices=("rf", "lr"), default="rf")
    parser.add_argument("--verify", action="store_true",
                        help="Verify reproduced metrics against data/frozen/paper-results/cost-sensitivity/summary.json.")
    parser.add_argument("--inventory-only", action="store_true",
                        help="Report columns and coverage without fitting models.")
    args = parser.parse_args()
    data = Path(__file__).resolve().parents[2] / "data/frozen/paper-results/cost-sensitivity"
    expected = json.loads((data / "summary.json").read_text())["datasets"]
    datasets = ("verus_unified", "rocq_complete240")
    schemes = ("survival", "pareto_artifact", "pareto_artifact_plus_runtime")
    groups = defaultdict(list)
    with (data / "rows.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            if row["dataset"] in datasets and row["scheme"] in schemes:
                groups[row["dataset"], row["scheme"]].append(
                    {
                        key: float(value) if key.startswith("delta_") else value
                        for key, value in row.items()
                        if value != ""
                    }
                )
    for dataset in datasets:
        for scheme in schemes:
            rows = groups[dataset, scheme]
            if args.inventory_only:
                names = sensitivity_features(rows, submitted=False)
                print(json.dumps({"dataset": dataset, "scheme": scheme, "rows": len(rows),
                                  "features": len(names), "columns": names,
                                  "verifier_costs": sorted(VERIFIER_COSTS.intersection(names))}))
                continue
            result = evaluate_rows(rows, submitted=False, model_kind=args.model)
            if args.verify and args.model == "rf":
                reference = expected[dataset]["schemes"][scheme]
                for key in (
                    "rows",
                    "tasks",
                    "task_heldout_accuracy",
                    "task_heldout_auc",
                    "fold_auc_ci95",
                ):
                    if not np.array_equal(np.round(result[key], 3), np.round(reference[key], 3)):
                        raise ValueError(f"{dataset}/{scheme}: {key} mismatch ({result[key]} vs {reference[key]})")
            print(
                f"{dataset}/{scheme} ({args.model}): {result['rows']} comparisons, AUC {result['task_heldout_auc']:.3f}"
            )


if __name__ == "__main__":
    main()
