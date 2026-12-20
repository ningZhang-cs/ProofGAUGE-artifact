#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import json
import math
import sys
import warnings
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any

import numpy as np
from sklearn.base import clone
from sklearn.ensemble import (
    HistGradientBoostingClassifier,
    HistGradientBoostingRegressor,
    RandomForestClassifier,
    RandomForestRegressor,
)
from sklearn.exceptions import ConvergenceWarning
from sklearn.feature_selection import SelectKBest, f_classif, f_regression
from sklearn.linear_model import ElasticNet, LogisticRegression, Ridge
from sklearn.metrics import mean_absolute_error, r2_score, roc_auc_score
from sklearn.model_selection import StratifiedGroupKFold
from sklearn.pipeline import Pipeline
from sklearn.preprocessing import StandardScaler


warnings.filterwarnings("ignore", category=FutureWarning)
warnings.filterwarnings("ignore", category=ConvergenceWarning)
warnings.filterwarnings("ignore", category=UserWarning)
warnings.filterwarnings("ignore", category=RuntimeWarning)

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_feature_views as fv2


@dataclass(frozen=True)
class Candidate:
    name: str
    estimator: Any
    transform: str = "raw"
    top_k: int | str = "all"
    task: str = "regression"
    sample_weight: str = "none"


@dataclass(frozen=True)
class SelectedCandidate:
    candidate: Candidate
    threshold: float
    inner_mean_cost: float
    inner_mae: float


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--feature-dir", type=Path, default=None)
    parser.add_argument("--output-dir", type=Path, default=None)
    parser.add_argument("--repeats", type=int, default=10)
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--inner-folds", type=int, default=3)
    parser.add_argument("--seed", type=int, default=20260618)
    parser.add_argument("--arms", default="verus,rocq,all")
    parser.add_argument("--views", default="size_and_layout,structure_only_v2,event_interaction_only_v2,full_atomic_v2,full_atomic_v2_plus_event_controls")
    parser.add_argument("--max-candidates", type=int, default=0, help="debug only; 0 means all")
    parser.add_argument("--threshold-mode", choices=["tuned", "zero"], default="tuned")
    parser.add_argument("--candidate-set", choices=["regression", "classification", "both"], default="regression")
    args = parser.parse_args()

    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = args.output_dir or REPO / f"runs/proofgauge-v1/feature-view-validation/{stamp}"
    output_dir.mkdir(parents=True, exist_ok=True)

    verus, rocq = load_feature_v2_inputs(args.feature_dir)
    combined = fv2.combine_datasets(verus, rocq)
    datasets = {"verus": verus, "rocq": rocq, "all": combined}
    arms = [item.strip() for item in args.arms.split(",") if item.strip()]
    views = [item.strip() for item in args.views.split(",") if item.strip()]
    candidates = candidate_grid(args.seed, candidate_set=args.candidate_set)
    if args.max_candidates > 0:
        candidates = candidates[: args.max_candidates]

    all_predictions: list[dict[str, Any]] = []
    all_fold_metrics: list[dict[str, Any]] = []
    summaries: dict[str, Any] = {}
    for arm in arms:
        dataset = datasets[arm]
        print(f"evaluating {arm}: {len(dataset['rows'])} rows, {len({row['task'] for row in dataset['rows']})} tasks", flush=True)
        arm_result = evaluate_arm(
            arm,
            dataset,
            views=views,
            candidates=candidates,
            repeats=args.repeats,
            folds=args.folds,
            inner_folds=args.inner_folds,
            seed=args.seed,
            threshold_mode=args.threshold_mode,
        )
        all_predictions.extend(arm_result["predictions"])
        all_fold_metrics.extend(arm_result["fold_metrics"])
        summaries[arm] = arm_result["summary"]
        write_partial(output_dir, all_predictions, all_fold_metrics, summaries, args)

    metrics = aggregate_all(all_predictions)
    repeat_metrics = aggregate_repeat_metrics(all_predictions)
    write_csv(output_dir / "feature_v2_formal_predictions.csv", all_predictions)
    write_csv(output_dir / "feature_v2_formal_fold_metrics.csv", all_fold_metrics)
    write_csv(output_dir / "feature_v2_formal_metrics.csv", metrics)
    write_csv(output_dir / "feature_v2_formal_repeat_metrics.csv", repeat_metrics)

    summary = {
        "output_dir": str(output_dir),
        "feature_dir": str(args.feature_dir) if args.feature_dir else "rebuilt from frozen source datasets",
        "repeats": args.repeats,
        "folds": args.folds,
        "inner_folds": args.inner_folds,
        "threshold_mode": args.threshold_mode,
        "candidate_set": args.candidate_set,
        "candidate_names": [candidate.name for candidate in candidates],
        "datasets": {arm: fv2.dataset_summary(datasets[arm]) for arm in arms},
        "arms": summaries,
        "top_metrics": top_metrics(metrics),
    }
    (output_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (output_dir / "summary.md").write_text(render_summary(summary, metrics, repeat_metrics), encoding="utf-8")
    print(json.dumps({"output_dir": str(output_dir), "summary": str(output_dir / "summary.md")}, indent=2), flush=True)


def load_feature_v2_inputs(feature_dir: Path | None) -> tuple[dict[str, Any], dict[str, Any]]:
    if feature_dir is not None:
        verus = read_json(feature_dir / "features_verus.json")
        rocq = read_json(feature_dir / "features_rocq.json")
        return verus, rocq
    return fv2.build_verus_v2(), fv2.build_rocq_v2()


def evaluate_arm(
    arm: str,
    dataset: dict[str, Any],
    *,
    views: list[str],
    candidates: list[Candidate],
    repeats: int,
    folds: int,
    inner_folds: int,
    seed: int,
    threshold_mode: str,
) -> dict[str, Any]:
    rows = dataset["rows"]
    predictions: list[dict[str, Any]] = []
    fold_metrics: list[dict[str, Any]] = []
    for view in views:
        feature_names = dataset["feature_views"].get(view, [])
        if not feature_names:
            continue
        x = fv2.matrix(rows, feature_names)
        y = np.asarray([fv2.signed_log_gap(row) for row in rows], dtype=float)
        y_sign = (y > 0).astype(int)
        groups = np.asarray([group_key(arm, row) for row in rows])
        for repeat in range(repeats):
            splitter = StratifiedGroupKFold(
                n_splits=safe_split_count(y_sign, groups, folds),
                shuffle=True,
                random_state=seed + repeat * 997,
            )
            for fold, (train_idx, test_idx) in enumerate(splitter.split(x, y_sign, groups)):
                selected = select_candidate_nested(
                    candidates,
                    x,
                    y,
                    y_sign,
                    groups,
                    rows,
                    train_idx=train_idx,
                    inner_folds=inner_folds,
                    seed=seed + repeat * 997 + fold * 37,
                    threshold_mode=threshold_mode,
                )
                pred = fit_predict(selected.candidate, x, y, y_sign, rows, train_idx, test_idx)
                fold_rows = []
                for local_index, row_index in enumerate(test_idx.tolist()):
                    source = rows[row_index]
                    score = float(pred[local_index])
                    choose_a = score > selected.threshold
                    selected_cost = fv2.cost_a(source) if choose_a else fv2.cost_b(source)
                    record = {
                        "arm": arm,
                        "view": view,
                        "repeat": repeat,
                        "fold": fold,
                        "row_index": row_index,
                        "task": source["task"],
                        "event_id": source.get("event_id", ""),
                        "event_type": source.get("event_type", ""),
                        "pair_id": source.get("pair_id", ""),
                        "features": len(feature_names),
                        "candidate": selected.candidate.name,
                        "threshold": selected.threshold,
                        "inner_mean_cost": selected.inner_mean_cost,
                        "inner_mae": selected.inner_mae,
                        "cost_a": fv2.cost_a(source),
                        "cost_b": fv2.cost_b(source),
                        "oracle_cost": min(fv2.cost_a(source), fv2.cost_b(source)),
                        "random_expected_cost": (fv2.cost_a(source) + fv2.cost_b(source)) / 2.0,
                        "selected_cost": selected_cost,
                        "true_signed_log_gap": float(y[row_index]),
                        "pred_signed_log_gap": score,
                        "true_a_better": int(y[row_index] > 0),
                        "pred_a_better": int(choose_a),
                        "correct": int(selected_cost == min(fv2.cost_a(source), fv2.cost_b(source))),
                    }
                    predictions.append(record)
                    fold_rows.append(record)
                fold_metrics.append({"arm": arm, "view": view, "repeat": repeat, "fold": fold, **metric_block(fold_rows)})
            print(f"  {arm}/{view}: repeat {repeat + 1}/{repeats} complete", flush=True)
    return {
        "predictions": predictions,
        "fold_metrics": fold_metrics,
        "summary": {
            "rows": len(rows),
            "tasks": len(set(group_key(arm, row) for row in rows)),
            "views": {view: len(dataset["feature_views"].get(view, [])) for view in views},
        },
    }


def select_candidate_nested(
    candidates: list[Candidate],
    x: np.ndarray,
    y: np.ndarray,
    y_sign: np.ndarray,
    groups: np.ndarray,
    rows: list[dict[str, Any]],
    *,
    train_idx: np.ndarray,
    inner_folds: int,
    seed: int,
    threshold_mode: str,
) -> SelectedCandidate:
    train_y_sign = y_sign[train_idx]
    train_groups = groups[train_idx]
    splitter = StratifiedGroupKFold(
        n_splits=safe_split_count(train_y_sign, train_groups, inner_folds),
        shuffle=True,
        random_state=seed,
    )
    best: tuple[float, float, str, SelectedCandidate] | None = None
    for candidate in candidates:
        oof_scores = np.zeros(len(train_idx), dtype=float)
        for inner_train_local, inner_val_local in splitter.split(x[train_idx], train_y_sign, train_groups):
            inner_train = train_idx[inner_train_local]
            inner_val = train_idx[inner_val_local]
            oof_scores[inner_val_local] = fit_predict(candidate, x, y, y_sign, rows, inner_train, inner_val)
        train_rows = [rows[int(i)] for i in train_idx.tolist()]
        threshold = 0.0 if threshold_mode == "zero" else tune_threshold(oof_scores, train_rows)
        selected_costs = [
            fv2.cost_a(row) if score > threshold else fv2.cost_b(row)
            for row, score in zip(train_rows, oof_scores)
        ]
        mean_cost = fv2.mean(selected_costs)
        if candidate.task == "classification":
            mae = 1.0 - fv2.safe_div(
                sum(int((score > threshold) == bool(sign)) for score, sign in zip(oof_scores, train_y_sign)),
                len(train_y_sign),
            )
        else:
            mae = float(mean_absolute_error(y[train_idx], oof_scores))
        key = (-mean_cost, -mae, candidate.name)
        selected = SelectedCandidate(candidate, threshold, mean_cost, mae)
        if best is None or key > best[:3]:
            best = (*key, selected)
    assert best is not None
    return best[3]


def fit_predict(
    candidate: Candidate,
    x: np.ndarray,
    y: np.ndarray,
    y_sign: np.ndarray,
    rows: list[dict[str, Any]],
    train_idx: np.ndarray,
    test_idx: np.ndarray,
) -> np.ndarray:
    model = pipeline(candidate, x.shape[1])
    if candidate.task == "classification":
        target = y_sign[train_idx]
        fit_kwargs = {}
        if candidate.sample_weight == "gap":
            fit_kwargs["model__sample_weight"] = np.asarray([
                abs(fv2.cost_a(rows[int(index)]) - fv2.cost_b(rows[int(index)]))
                for index in train_idx.tolist()
            ], dtype=float)
        model.fit(x[train_idx], target, **fit_kwargs)
        estimator = model.named_steps["model"]
        if hasattr(estimator, "predict_proba"):
            return np.asarray(model.predict_proba(x[test_idx])[:, 1] - 0.5, dtype=float)
        if hasattr(estimator, "decision_function"):
            return np.asarray(model.decision_function(x[test_idx]), dtype=float)
        return np.asarray(model.predict(x[test_idx]) - 0.5, dtype=float)
    model.fit(x[train_idx], y[train_idx])
    return np.asarray(model.predict(x[test_idx]), dtype=float)


def tune_threshold(scores: np.ndarray, rows: list[dict[str, Any]]) -> float:
    finite = np.asarray([score for score in scores if math.isfinite(float(score))], dtype=float)
    if len(finite) == 0:
        return 0.0
    candidates: list[float] = [float(np.min(finite) - 1e-9), float(np.max(finite) + 1e-9), 0.0]
    candidates.extend(float(value) for value in np.unique(np.quantile(finite, np.linspace(0.02, 0.98, 61))))
    best_threshold = candidates[0]
    best_cost = math.inf
    for threshold in candidates:
        cost = fv2.mean(
            fv2.cost_a(row) if score > threshold else fv2.cost_b(row)
            for row, score in zip(rows, scores)
        )
        if cost < best_cost:
            best_cost = cost
            best_threshold = threshold
    return best_threshold


def candidate_grid(seed: int, *, candidate_set: str = "regression") -> list[Candidate]:
    out: list[Candidate] = []
    if candidate_set in {"regression", "both"}:
        for alpha in [0.1, 1.0, 10.0, 100.0]:
            out.append(Candidate(f"ridge_raw_a{alpha}", Ridge(alpha=alpha), transform="raw"))
            out.append(Candidate(f"ridge_signed_sqrt_a{alpha}", Ridge(alpha=alpha), transform="signed_sqrt"))
        for alpha in [0.001, 0.01, 0.1]:
            out.append(Candidate(
                f"elasticnet_raw_a{alpha}",
                ElasticNet(alpha=alpha, l1_ratio=0.3, max_iter=10000, random_state=seed),
            ))
        for top_k in [20, 40]:
            for alpha in [1.0, 10.0]:
                out.append(Candidate(f"ridge_raw_top{top_k}_a{alpha}", Ridge(alpha=alpha), transform="raw", top_k=top_k))
        out.append(Candidate(
            "rf_reg_d4_leaf8",
            RandomForestRegressor(n_estimators=160, max_depth=4, min_samples_leaf=8, random_state=seed, n_jobs=-1),
        ))
        out.append(Candidate(
            "hgb_reg_lr0.05_leaf15",
            HistGradientBoostingRegressor(max_iter=120, learning_rate=0.05, max_leaf_nodes=15, random_state=seed),
        ))
    if candidate_set in {"classification", "both"}:
        for transform in ["raw", "signed_sqrt"]:
            for top_k in ["all", 20, 40]:
                for c_value in [0.1, 1.0, 10.0]:
                    out.append(Candidate(
                        f"logreg_cls_{transform}_top{top_k}_c{c_value}",
                        LogisticRegression(C=c_value, class_weight="balanced", max_iter=3000, solver="liblinear"),
                        transform=transform,
                        top_k=top_k,
                        task="classification",
                        sample_weight="gap",
                    ))
        for depth, leaf in [(3, 8), (5, 5)]:
            out.append(Candidate(
                f"rf_cls_d{depth}_leaf{leaf}",
                RandomForestClassifier(
                    n_estimators=220,
                    max_depth=depth,
                    min_samples_leaf=leaf,
                    random_state=seed,
                    n_jobs=-1,
                    class_weight="balanced",
                ),
                task="classification",
                sample_weight="gap",
            ))
        for leaves in [7, 15]:
            out.append(Candidate(
                f"hgb_cls_lr0.05_leaf{leaves}",
                HistGradientBoostingClassifier(max_iter=120, learning_rate=0.05, max_leaf_nodes=leaves, random_state=seed),
                task="classification",
                sample_weight="gap",
            ))
    return out


def pipeline(candidate: Candidate, feature_count: int) -> Pipeline:
    steps: list[tuple[str, Any]] = [("odd", OddTransform(candidate.transform)), ("scale", StandardScaler(with_mean=False))]
    if candidate.top_k != "all":
        score_func = f_classif if candidate.task == "classification" else f_regression
        steps.append(("select", SelectKBest(score_func=score_func, k=min(int(candidate.top_k), feature_count))))
    steps.append(("model", clone(candidate.estimator)))
    return Pipeline(steps)


class OddTransform:
    def __init__(self, mode: str = "raw") -> None:
        self.mode = mode

    def fit(self, x: np.ndarray, y: np.ndarray | None = None) -> "OddTransform":
        _ = y
        return self

    def transform(self, x: np.ndarray) -> np.ndarray:
        if self.mode == "raw":
            return x
        if self.mode == "signed_sqrt":
            return np.sign(x) * np.sqrt(np.abs(x))
        raise ValueError(self.mode)


def aggregate_all(predictions: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for (arm, view), items in sorted(group_by(predictions, "arm", "view").items()):
        rows.append({"arm": arm, "view": view, **metric_block(items)})
    return rows


def aggregate_repeat_metrics(predictions: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for (arm, view, repeat), items in sorted(group_by(predictions, "arm", "view", "repeat").items()):
        rows.append({"arm": arm, "view": view, "repeat": repeat, **metric_block(items)})
    return rows


def metric_block(rows: list[dict[str, Any]]) -> dict[str, Any]:
    selected = [float(row["selected_cost"]) for row in rows]
    random_cost = [float(row["random_expected_cost"]) for row in rows]
    oracle = [float(row["oracle_cost"]) for row in rows]
    y_true = [float(row["true_signed_log_gap"]) for row in rows]
    y_pred = [float(row["pred_signed_log_gap"]) for row in rows]
    sign_true = [int(row["true_a_better"]) for row in rows]
    sign_pred = [int(row["pred_a_better"]) for row in rows]
    random_mean = fv2.mean(random_cost)
    oracle_mean = fv2.mean(oracle)
    selected_mean = fv2.mean(selected)
    random_regret = random_mean - oracle_mean
    regret = selected_mean - oracle_mean
    out = {
        "rows": len(rows),
        "unique_rows": len({(row["arm"], row["row_index"]) for row in rows}),
        "tasks": len({row["task"] for row in rows}),
        "features": int(rows[0]["features"]) if rows else 0,
        "mean_selected_cost": selected_mean,
        "mean_random_cost": random_mean,
        "mean_oracle_cost": oracle_mean,
        "mean_regret": regret,
        "cost_reduction_vs_random": fv2.safe_div(random_mean - selected_mean, random_mean),
        "regret_reduction_vs_random": fv2.safe_div(random_regret - regret, random_regret),
        "oracle_gap_remaining": fv2.safe_div(regret, random_regret),
        "pairwise_choice_accuracy": fv2.safe_div(sum(int(row["correct"]) for row in rows), len(rows)),
        "mae_signed_log_gap": float(mean_absolute_error(y_true, y_pred)) if rows else math.nan,
        "r2_signed_log_gap": float(r2_score(y_true, y_pred)) if len(rows) > 1 else math.nan,
        "spearman_signed_log_gap": fv2.spearman(y_true, y_pred),
        "sign_accuracy": fv2.safe_div(sum(int(a == b) for a, b in zip(sign_true, sign_pred)), len(rows)),
        "selected_candidates": json.dumps(dict(Counter(str(row["candidate"]) for row in rows).most_common()), sort_keys=True),
    }
    try:
        out["auc"] = float(roc_auc_score(sign_true, y_pred))
    except Exception:
        out["auc"] = math.nan
    return out


def group_by(rows: list[dict[str, Any]], *keys: str) -> dict[tuple[Any, ...], list[dict[str, Any]]]:
    grouped: dict[tuple[Any, ...], list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        grouped[tuple(row[key] for key in keys)].append(row)
    return grouped


def group_key(arm: str, row: dict[str, Any]) -> str:
    return f"{row.get('arm', arm)}::{row['task']}"


def safe_split_count(y: np.ndarray, groups: np.ndarray, requested: int) -> int:
    class_counts = Counter(y.tolist())
    return max(2, min(requested, len(set(groups.tolist())), min(class_counts.values())))


def top_metrics(metrics: list[dict[str, Any]]) -> dict[str, Any]:
    output = {}
    for arm, items in group_by(metrics, "arm").items():
        best = min(items, key=lambda row: (float(row["mean_selected_cost"]), float(row["mae_signed_log_gap"])))
        output[str(arm[0] if isinstance(arm, tuple) else arm)] = best
    return output


def write_partial(
    output_dir: Path,
    predictions: list[dict[str, Any]],
    fold_metrics: list[dict[str, Any]],
    summaries: dict[str, Any],
    args: argparse.Namespace,
) -> None:
    write_csv(output_dir / "feature_v2_formal_predictions.partial.csv", predictions)
    write_csv(output_dir / "feature_v2_formal_fold_metrics.partial.csv", fold_metrics)
    partial_summary = {
        "repeats": args.repeats,
        "folds": args.folds,
        "inner_folds": args.inner_folds,
        "threshold_mode": args.threshold_mode,
        "arms": summaries,
    }
    (output_dir / "summary.partial.json").write_text(json.dumps(partial_summary, indent=2), encoding="utf-8")


def render_summary(
    summary: dict[str, Any],
    metrics: list[dict[str, Any]],
    repeat_metrics: list[dict[str, Any]],
) -> str:
    lines = [
        "# Feature v2 Formal Evaluation",
        "",
        f"- repeats: {summary['repeats']}",
        f"- folds: {summary['folds']}",
        f"- inner folds: {summary['inner_folds']}",
        "- split: task-held-out; model and threshold selection are inner-train only",
        "",
        "## Dataset",
    ]
    for arm, info in summary["datasets"].items():
        lines.append(f"- {arm}: {info['rows']} rows, {info['tasks']} tasks, views={info['feature_views']}")
    lines.extend([
        "",
        "## Main Metrics",
        "| arm | view | features | mean cost | regret red. | choice acc | MAE | R2 | AUC |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for row in sorted(metrics, key=lambda item: (item["arm"], item["view"])):
        lines.append(
            f"| {row['arm']} | {row['view']} | {row['features']} | "
            f"{row['mean_selected_cost']:.3f} | {row['regret_reduction_vs_random']:.3f} | "
            f"{row['pairwise_choice_accuracy']:.3f} | {row['mae_signed_log_gap']:.3f} | "
            f"{row['r2_signed_log_gap']:.3f} | {row['auc']:.3f} |"
        )
    lines.extend([
        "",
        "## Per-Repeat Mean +- Std",
        "| arm | view | cost mean | cost std | acc mean | acc std | regret red. mean | regret red. std |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ])
    for (arm, view), items in sorted(group_by(repeat_metrics, "arm", "view").items()):
        lines.append(
            f"| {arm} | {view} | "
            f"{mean_float(items, 'mean_selected_cost'):.3f} | {std_float(items, 'mean_selected_cost'):.3f} | "
            f"{mean_float(items, 'pairwise_choice_accuracy'):.3f} | {std_float(items, 'pairwise_choice_accuracy'):.3f} | "
            f"{mean_float(items, 'regret_reduction_vs_random'):.3f} | {std_float(items, 'regret_reduction_vs_random'):.3f} |"
        )
    return "\n".join(lines) + "\n"


def mean_float(rows: list[dict[str, Any]], key: str) -> float:
    return fv2.mean(float(row[key]) for row in rows)


def std_float(rows: list[dict[str, Any]], key: str) -> float:
    values = [float(row[key]) for row in rows]
    if len(values) < 2:
        return 0.0
    mean = fv2.mean(values)
    return math.sqrt(sum((value - mean) ** 2 for value in values) / (len(values) - 1))


def read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    keys = sorted({key for row in rows for key in row})
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=keys)
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
