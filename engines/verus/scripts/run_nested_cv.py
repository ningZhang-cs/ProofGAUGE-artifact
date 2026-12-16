#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import json
import math
import os
import warnings
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
from sklearn.base import BaseEstimator, TransformerMixin, clone
from sklearn.ensemble import ExtraTreesClassifier, HistGradientBoostingClassifier
from sklearn.exceptions import ConvergenceWarning
from sklearn.feature_selection import SelectKBest, f_classif
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import accuracy_score, roc_auc_score
from sklearn.model_selection import StratifiedGroupKFold
from sklearn.pipeline import Pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.svm import LinearSVC

os.environ.setdefault("MPLCONFIGDIR", "/private/tmp/matplotlib-cache")

try:
    from xgboost import XGBClassifier
except Exception:
    XGBClassifier = None

try:
    from lightgbm import LGBMClassifier
except Exception:
    LGBMClassifier = None

warnings.filterwarnings("ignore", category=UserWarning, module=r"sklearn\.feature_selection.*")
warnings.filterwarnings(
    "ignore",
    message=r"X does not have valid feature names, but LGBMClassifier was fitted.*",
    category=UserWarning,
)
warnings.filterwarnings("ignore", category=RuntimeWarning, module=r"sklearn\.feature_selection.*")
warnings.filterwarnings("ignore", category=FutureWarning, module="sklearn.linear_model")
warnings.filterwarnings("ignore", category=ConvergenceWarning, module="sklearn.svm")


@dataclass(frozen=True)
class Candidate:
    candidate_id: str
    family: str
    estimator: Any
    top_k: int | str = "all"
    transform: str = "raw"
    scale: bool = False
    antisymmetric_wrapper: bool = False


class OddFeatureExpander(BaseEstimator, TransformerMixin):
    def __init__(self, mode: str = "raw") -> None:
        self.mode = mode

    def fit(self, x: np.ndarray, y: np.ndarray | None = None) -> OddFeatureExpander:
        _ = y
        return self

    def transform(self, x: np.ndarray) -> np.ndarray:
        if self.mode == "raw":
            return x
        sign = np.sign(x)
        features = [x]
        if self.mode in {"odd_log", "odd_all"}:
            features.append(sign * np.log1p(np.abs(x)))
        if self.mode in {"odd_sqrt", "odd_all"}:
            features.append(sign * np.sqrt(np.abs(x)))
        if self.mode == "odd_all":
            features.append(sign * (np.abs(x) > 0).astype(float))
        return np.concatenate(features, axis=1)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Nested task-held-out proof selection model evaluation."
    )
    parser.add_argument("--dataset-json", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--tag", default="paper")
    parser.add_argument("--seed", type=int, default=31)
    parser.add_argument("--outer-folds", type=int, default=5)
    parser.add_argument("--inner-folds", type=int, default=4)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--max-candidates", type=int, default=None)
    parser.add_argument(
        "--families",
        default=None,
        help=(
            "Optional comma-separated family allowlist, e.g. "
            "logistic_l2,logistic_elasticnet,xgboost,lightgbm."
        ),
    )
    parser.add_argument(
        "--include-escape-features",
        action="store_true",
        help="Include assume/admit/unimplemented/external_body/assert_false features.",
    )
    args = parser.parse_args()

    dataset = json.loads(args.dataset_json.read_text(encoding="utf-8"))
    rows = dataset["rows"]
    feature_names = _filter_feature_names(
        list(dataset["feature_names"]),
        include_escape_features=args.include_escape_features,
    )
    if len(rows) < max(20, args.outer_folds):
        raise SystemExit(f"Not enough rows: {len(rows)}")

    y = np.array([int(row["label_a_better"]) for row in rows], dtype=int)
    groups = np.array([str(row["task"]) for row in rows])
    candidates = _paper_candidates(seed=args.seed)
    if args.families:
        allowed = {family.strip() for family in args.families.split(",") if family.strip()}
        candidates = [candidate for candidate in candidates if candidate.family in allowed]
    if args.max_candidates is not None:
        candidates = candidates[: args.max_candidates]
    if not candidates:
        raise SystemExit("No candidates selected; check --families/--max-candidates.")

    evaluation = run_nested_evaluation(
        rows=rows,
        feature_names=feature_names,
        candidates=candidates,
        outer_folds=args.outer_folds,
        inner_folds=args.inner_folds,
        repeats=args.repeats,
        seed=args.seed,
    )

    output = args.output_dir
    output.mkdir(parents=True, exist_ok=True)
    prefix = f"nested_cv_{args.tag}"
    manifest_path = output / f"{prefix}_manifest.json"
    predictions_path = output / f"{prefix}_predictions.csv"
    selections_path = output / f"{prefix}_model_selections.csv"
    report_path = output / f"{prefix}_report.md"

    manifest = {
        "dataset_json": str(args.dataset_json),
        "tag": args.tag,
        "filters": {
            "include_escape_features": args.include_escape_features,
            "families": args.families,
        },
        "protocol": {
            "outer_folds": args.outer_folds,
            "inner_folds": args.inner_folds,
            "repeats": args.repeats,
            "seed": args.seed,
            "outer_group": "task",
            "selection_metric": "inner AUC, then inner accuracy",
            "test_rule": "outer test tasks are never used for model selection",
        },
        "dependencies": {
            "xgboost_available": XGBClassifier is not None,
            "lightgbm_available": LGBMClassifier is not None,
        },
        "data": {
            "rows": len(rows),
            "tasks": len(set(groups.tolist())),
            "features": len(feature_names),
            "positive_labels": int(y.sum()),
            "negative_labels": int(len(y) - y.sum()),
        },
        "candidate_count": len(candidates),
        "candidate_families": dict(Counter(candidate.family for candidate in candidates)),
        "dataset_audit": {
            key: value for key, value in dataset.get("audit", {}).items()
            if key != "source_summary"
        },
        "evaluation": evaluation,
    }
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    _write_csv(predictions_path, evaluation["predictions"])
    _write_csv(selections_path, evaluation["selections"])
    report_path.write_text(_render_report(manifest), encoding="utf-8")

    print(json.dumps({
        "rows": len(rows),
        "tasks": len(set(groups.tolist())),
        "candidate_count": len(candidates),
        "candidate_families": manifest["candidate_families"],
        "nested_accuracy": evaluation["pooled_metrics"]["accuracy"],
        "nested_auc": evaluation["pooled_metrics"]["auc"],
        "majority_accuracy": evaluation["baseline_metrics"]["majority_accuracy"],
        "selected_candidate_counts": evaluation["selected_candidate_counts"],
        "selected_family_counts": evaluation["selected_family_counts"],
        "outputs": {
            "manifest": str(manifest_path),
            "predictions_csv": str(predictions_path),
            "model_selections_csv": str(selections_path),
            "report": str(report_path),
        },
    }, indent=2))


def run_nested_evaluation(
    *,
    rows: list[dict[str, Any]],
    feature_names: list[str],
    candidates: list[Candidate],
    outer_folds: int,
    inner_folds: int,
    repeats: int,
    seed: int,
) -> dict[str, Any]:
    x = _matrix(rows, feature_names)
    y = np.array([int(row["label_a_better"]) for row in rows], dtype=int)
    groups = np.array([str(row["task"]) for row in rows])
    prediction_rows: list[dict[str, Any]] = []
    selection_rows: list[dict[str, Any]] = []

    for repeat_index in range(repeats):
        repeat_seed = seed + repeat_index * 997
        splitter = StratifiedGroupKFold(
            n_splits=_safe_split_count(y, groups, outer_folds),
            shuffle=True,
            random_state=repeat_seed,
        )
        for fold_id, (train_idx, test_idx) in enumerate(splitter.split(x, y, groups)):
            selected, inner_eval = _select_candidate_nested(
                candidates=candidates,
                x=x[train_idx],
                y=y[train_idx],
                groups=groups[train_idx],
                inner_folds=inner_folds,
                seed=repeat_seed + fold_id,
            )
            pipeline = _pipeline(selected)
            train_x, train_y = _training_data_for_candidate(
                selected,
                x[train_idx],
                y[train_idx],
            )
            pipeline.fit(train_x, train_y)
            test_scores = _candidate_scores(selected, pipeline, x[test_idx])
            test_predictions = (test_scores > 0).astype(int)
            train_majority = int(np.mean(y[train_idx]) >= 0.5)
            for local_index, row_index in enumerate(test_idx.tolist()):
                row = rows[row_index]
                prediction_rows.append({
                    "repeat": repeat_index,
                    "outer_fold": fold_id,
                    "row_index": row_index,
                    "task": row["task"],
                    "pair_id": row["pair_id"],
                    "event_id": row["event_id"],
                    "event_type": row.get("event_type"),
                    "label": int(y[row_index]),
                    "score": float(test_scores[local_index]),
                    "prediction": int(test_predictions[local_index]),
                    "correct": int(test_predictions[local_index] == y[row_index]),
                    "majority_prediction": train_majority,
                    "majority_correct": int(train_majority == y[row_index]),
                    "selected_candidate": selected.candidate_id,
                    "selected_family": selected.family,
                })
            selection_rows.append({
                "repeat": repeat_index,
                "outer_fold": fold_id,
                "selected_candidate": selected.candidate_id,
                "selected_family": selected.family,
                "selected_top_k": selected.top_k,
                "selected_transform": selected.transform,
                "inner_accuracy": inner_eval["accuracy"],
                "inner_auc": inner_eval["auc"],
                "outer_test_rows": int(len(test_idx)),
                "outer_test_tasks": int(len(set(groups[test_idx].tolist()))),
                "outer_accuracy": float(accuracy_score(y[test_idx], test_predictions)),
                "outer_auc": _safe_auc(y[test_idx], test_scores),
            })

    repeat_metrics = _repeat_metrics(prediction_rows)
    pooled_metrics = _classification_metrics(
        [row["label"] for row in prediction_rows],
        [row["prediction"] for row in prediction_rows],
        [row["score"] for row in prediction_rows],
    )
    baseline_metrics = {
        "majority_accuracy": (
            sum(int(row["majority_correct"]) for row in prediction_rows)
            / len(prediction_rows)
            if prediction_rows
            else None
        )
    }
    selected_candidate_counts = Counter(
        str(row["selected_candidate"]) for row in selection_rows
    )
    selected_family_counts = Counter(str(row["selected_family"]) for row in selection_rows)
    return {
        "pooled_metrics": pooled_metrics,
        "repeat_metrics": repeat_metrics,
        "mean_accuracy": _mean_ci([row["accuracy"] for row in repeat_metrics]),
        "mean_auc": _mean_ci([
            row["auc"] for row in repeat_metrics if row["auc"] is not None
        ]),
        "baseline_metrics": baseline_metrics,
        "selected_candidate_counts": dict(selected_candidate_counts.most_common()),
        "selected_family_counts": dict(selected_family_counts.most_common()),
        "selections": selection_rows,
        "predictions": prediction_rows,
        "top_features": _aggregate_selected_feature_importance(
            rows,
            feature_names,
            candidates,
            selection_rows,
        ),
    }


def _select_candidate_nested(
    *,
    candidates: list[Candidate],
    x: np.ndarray,
    y: np.ndarray,
    groups: np.ndarray,
    inner_folds: int,
    seed: int,
) -> tuple[Candidate, dict[str, Any]]:
    evaluations = []
    for candidate in candidates:
        evaluations.append(_evaluate_candidate_cv(
            candidate=candidate,
            x=x,
            y=y,
            groups=groups,
            folds=inner_folds,
            seed=seed,
        ))
    evaluations.sort(
        key=lambda item: (
            item["auc"] if item["auc"] is not None else -1.0,
            item["accuracy"],
            item["candidate"].candidate_id,
        ),
        reverse=True,
    )
    best = evaluations[0]
    return best["candidate"], {
        "accuracy": best["accuracy"],
        "auc": best["auc"],
    }


def _evaluate_candidate_cv(
    *,
    candidate: Candidate,
    x: np.ndarray,
    y: np.ndarray,
    groups: np.ndarray,
    folds: int,
    seed: int,
) -> dict[str, Any]:
    splitter = StratifiedGroupKFold(
        n_splits=_safe_split_count(y, groups, folds),
        shuffle=True,
        random_state=seed,
    )
    scores = np.zeros(len(y), dtype=float)
    predictions = np.zeros(len(y), dtype=int)
    for train_idx, test_idx in splitter.split(x, y, groups):
        pipeline = _pipeline(candidate)
        train_x, train_y = _training_data_for_candidate(
            candidate,
            x[train_idx],
            y[train_idx],
        )
        pipeline.fit(train_x, train_y)
        fold_scores = _candidate_scores(candidate, pipeline, x[test_idx])
        scores[test_idx] = fold_scores
        predictions[test_idx] = (fold_scores > 0).astype(int)
    return {
        "candidate": candidate,
        "accuracy": float(accuracy_score(y, predictions)),
        "auc": _safe_auc(y, scores),
    }


def _paper_candidates(seed: int) -> list[Candidate]:
    candidates: list[Candidate] = []
    top_ks: list[int | str] = [20, 40, "all"]
    transforms = ["raw", "odd_sqrt"]
    c_values = [0.1, 0.3, 1.0]

    for transform in transforms:
        for top_k in top_ks:
            for c_value in c_values:
                candidates.append(Candidate(
                    candidate_id=f"logreg_l2_{transform}_top{top_k}_c{_slug(c_value)}",
                    family="logistic_l2",
                    estimator=LogisticRegression(
                        C=c_value,
                        penalty="l2",
                        fit_intercept=False,
                        solver="lbfgs",
                        max_iter=5000,
                    ),
                    top_k=top_k,
                    transform=transform,
                    scale=True,
                ))
                for l1_ratio in [0.2, 0.5, 0.8]:
                    candidates.append(Candidate(
                        candidate_id=(
                            f"logreg_elasticnet_{transform}_top{top_k}_"
                            f"c{_slug(c_value)}_l1r{_slug(l1_ratio)}"
                        ),
                        family="logistic_elasticnet",
                        estimator=LogisticRegression(
                            C=c_value,
                            penalty="elasticnet",
                            l1_ratio=l1_ratio,
                            fit_intercept=False,
                            solver="saga",
                            max_iter=10000,
                            tol=1e-3,
                            random_state=seed,
                        ),
                        top_k=top_k,
                        transform=transform,
                        scale=True,
                    ))
                candidates.append(Candidate(
                    candidate_id=f"linear_svm_{transform}_top{top_k}_c{_slug(c_value)}",
                    family="linear_svm",
                    estimator=LinearSVC(
                        C=c_value,
                        fit_intercept=False,
                        dual="auto",
                        max_iter=8000,
                    ),
                    top_k=top_k,
                    transform=transform,
                    scale=True,
                ))

    for top_k in [40, "all"]:
        for depth in [3, 5, None]:
            candidates.append(Candidate(
                candidate_id=f"extra_trees_top{top_k}_d{depth}_leaf5",
                family="extra_trees",
                estimator=ExtraTreesClassifier(
                    n_estimators=300,
                    max_depth=depth,
                    min_samples_leaf=5,
                    random_state=seed,
                    class_weight="balanced",
                    n_jobs=-1,
                ),
                top_k=top_k,
                antisymmetric_wrapper=True,
            ))

    for top_k in [40, "all"]:
        for depth in [2, 3]:
            for learning_rate in [0.03, 0.1]:
                candidates.append(Candidate(
                    candidate_id=(
                        f"hist_gb_top{top_k}_d{depth}_lr{_slug(learning_rate)}"
                    ),
                    family="hist_gradient_boosting",
                    estimator=HistGradientBoostingClassifier(
                        max_iter=100,
                        max_leaf_nodes=2 ** depth,
                        learning_rate=learning_rate,
                        l2_regularization=0.1,
                        random_state=seed,
                    ),
                    top_k=top_k,
                    antisymmetric_wrapper=True,
                ))

    if XGBClassifier is not None:
        for top_k in [40, "all"]:
            for depth in [2, 3]:
                for learning_rate in [0.03, 0.1]:
                    candidates.append(Candidate(
                        candidate_id=f"xgboost_top{top_k}_d{depth}_lr{_slug(learning_rate)}",
                        family="xgboost",
                        estimator=XGBClassifier(
                            n_estimators=120,
                            max_depth=depth,
                            learning_rate=learning_rate,
                            subsample=0.85,
                            colsample_bytree=0.85,
                            reg_lambda=1.0,
                            objective="binary:logistic",
                            eval_metric="logloss",
                            random_state=seed,
                            n_jobs=1,
                            verbosity=0,
                        ),
                        top_k=top_k,
                        antisymmetric_wrapper=True,
                    ))

    if LGBMClassifier is not None:
        for top_k in [40, "all"]:
            for num_leaves in [7, 15]:
                for learning_rate in [0.03, 0.1]:
                    candidates.append(Candidate(
                        candidate_id=(
                            f"lightgbm_top{top_k}_leaves{num_leaves}_"
                            f"lr{_slug(learning_rate)}"
                        ),
                        family="lightgbm",
                        estimator=LGBMClassifier(
                            n_estimators=120,
                            num_leaves=num_leaves,
                            learning_rate=learning_rate,
                            min_child_samples=5,
                            subsample=0.85,
                            colsample_bytree=0.85,
                            reg_lambda=1.0,
                            objective="binary",
                            random_state=seed,
                            n_jobs=1,
                            verbose=-1,
                        ),
                        top_k=top_k,
                        antisymmetric_wrapper=True,
                    ))
    return candidates


def _pipeline(candidate: Candidate) -> Pipeline:
    steps: list[tuple[str, Any]] = [("odd", OddFeatureExpander(candidate.transform))]
    if candidate.scale:
        steps.append(("scale", StandardScaler(with_mean=False)))
    if candidate.top_k != "all":
        steps.append(("select", SelectKBest(score_func=f_classif, k=int(candidate.top_k))))
    steps.append(("model", clone(candidate.estimator)))
    return Pipeline(steps)


def _training_data_for_candidate(
    candidate: Candidate,
    x: np.ndarray,
    y: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    if not candidate.antisymmetric_wrapper:
        return x, y
    return np.concatenate([x, -x], axis=0), np.concatenate([y, 1 - y], axis=0)


def _candidate_scores(candidate: Candidate, model: Pipeline, x: np.ndarray) -> np.ndarray:
    if candidate.antisymmetric_wrapper:
        return _positive_scores(model, x) - _positive_scores(model, -x)
    return _raw_scores(model, x)


def _raw_scores(model: Pipeline, x: np.ndarray) -> np.ndarray:
    if hasattr(model, "decision_function"):
        return np.asarray(model.decision_function(x), dtype=float)
    if hasattr(model, "predict_proba"):
        proba = model.predict_proba(x)
        return np.asarray(proba[:, 1] - 0.5, dtype=float)
    pred = model.predict(x)
    return np.asarray(pred * 2 - 1, dtype=float)


def _positive_scores(model: Pipeline, x: np.ndarray) -> np.ndarray:
    if hasattr(model, "predict_proba"):
        return np.asarray(model.predict_proba(x)[:, 1], dtype=float)
    if hasattr(model, "decision_function"):
        return np.asarray(model.decision_function(x), dtype=float)
    return np.asarray(model.predict(x), dtype=float)


def _aggregate_selected_feature_importance(
    rows: list[dict[str, Any]],
    feature_names: list[str],
    candidates: list[Candidate],
    selections: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    if not selections:
        return []
    x = _matrix(rows, feature_names)
    y = np.array([int(row["label_a_better"]) for row in rows], dtype=int)
    by_id = {candidate.candidate_id: candidate for candidate in candidates}
    importance: defaultdict[str, float] = defaultdict(float)
    for candidate_id, count in Counter(
        str(row["selected_candidate"]) for row in selections
    ).items():
        candidate = by_id[candidate_id]
        pipeline = _pipeline(candidate)
        train_x, train_y = _training_data_for_candidate(candidate, x, y)
        pipeline.fit(train_x, train_y)
        for item in _top_features(pipeline, feature_names, candidate):
            importance[item["feature"]] += float(item["importance"]) * count
    ranked = sorted(importance.items(), key=lambda item: item[1], reverse=True)
    return [
        {"feature": name, "importance": value, "rank": index}
        for index, (name, value) in enumerate(ranked[:30], start=1)
    ]


def _top_features(
    model: Pipeline,
    feature_names: list[str],
    candidate: Candidate,
) -> list[dict[str, Any]]:
    names = _expanded_feature_names(feature_names, candidate.transform)
    if "select" in model.named_steps:
        selector = model.named_steps["select"]
        names = [
            name for name, keep in zip(names, selector.get_support(), strict=True) if keep
        ]
    estimator = model.named_steps["model"]
    values: np.ndarray | None = None
    if hasattr(estimator, "coef_"):
        values = np.abs(np.asarray(estimator.coef_)).reshape(-1)
    elif hasattr(estimator, "feature_importances_"):
        values = np.asarray(estimator.feature_importances_).reshape(-1)
    if values is None or len(values) != len(names):
        return []
    ranked = sorted(
        zip(names, values.tolist(), strict=True),
        key=lambda item: item[1],
        reverse=True,
    )
    return [
        {"feature": name, "importance": float(value), "rank": index}
        for index, (name, value) in enumerate(ranked[:25], start=1)
    ]


def _expanded_feature_names(feature_names: list[str], transform: str) -> list[str]:
    if transform == "raw":
        return feature_names[:]
    names = feature_names[:]
    if transform in {"odd_log", "odd_all"}:
        names.extend([f"{name}__odd_log1p_abs" for name in feature_names])
    if transform in {"odd_sqrt", "odd_all"}:
        names.extend([f"{name}__odd_sqrt_abs" for name in feature_names])
    if transform == "odd_all":
        names.extend([f"{name}__signed_nonzero" for name in feature_names])
    return names


def _filter_feature_names(
    feature_names: list[str],
    *,
    include_escape_features: bool,
) -> list[str]:
    if include_escape_features:
        return feature_names
    denied = (
        "assume_count",
        "admit_count",
        "todo_count",
        "unimplemented_count",
        "assert_false_count",
        "external_body_count",
    )
    return [
        feature
        for feature in feature_names
        if not any(feature.removeprefix("delta_") == name for name in denied)
    ]


def _matrix(rows: list[dict[str, Any]], feature_names: list[str]) -> np.ndarray:
    return np.asarray([
        [_feature_number(row.get(feature)) for feature in feature_names]
        for row in rows
    ], dtype=float)


def _feature_number(value: Any) -> float:
    if isinstance(value, bool):
        return float(value)
    if isinstance(value, int | float):
        number = float(value)
        return 0.0 if math.isnan(number) or math.isinf(number) else number
    return 0.0


def _safe_split_count(y: np.ndarray, groups: np.ndarray, requested: int) -> int:
    class_counts = np.bincount(y.astype(int), minlength=2)
    split_count = min(requested, len(set(groups.tolist())), int(class_counts.min()))
    if split_count < 2:
        raise ValueError(
            "Need at least two groups and two labels in each class for grouped CV."
        )
    return split_count


def _classification_metrics(
    labels: list[int],
    predictions: list[int],
    scores: list[float],
) -> dict[str, Any]:
    y = np.asarray(labels, dtype=int)
    pred = np.asarray(predictions, dtype=int)
    score = np.asarray(scores, dtype=float)
    return {
        "n": int(len(y)),
        "accuracy": float(accuracy_score(y, pred)) if len(y) else None,
        "auc": _safe_auc(y, score),
        "positive_labels": int(y.sum()),
        "negative_labels": int(len(y) - y.sum()),
    }


def _repeat_metrics(prediction_rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for repeat in sorted({int(row["repeat"]) for row in prediction_rows}):
        subset = [row for row in prediction_rows if int(row["repeat"]) == repeat]
        metrics = _classification_metrics(
            [int(row["label"]) for row in subset],
            [int(row["prediction"]) for row in subset],
            [float(row["score"]) for row in subset],
        )
        rows.append({"repeat": repeat, **metrics})
    return rows


def _safe_auc(y: np.ndarray, scores: np.ndarray) -> float | None:
    if len(set(y.tolist())) < 2:
        return None
    return float(roc_auc_score(y, scores))


def _mean_ci(values: list[float]) -> dict[str, float | None]:
    clean = [float(value) for value in values if value is not None]
    if not clean:
        return {"mean": None, "std": None, "ci95": None}
    mean = float(np.mean(clean))
    std = float(np.std(clean, ddof=1)) if len(clean) > 1 else 0.0
    ci95 = 1.96 * std / math.sqrt(len(clean)) if len(clean) > 1 else 0.0
    return {"mean": mean, "std": std, "ci95": ci95}


def _write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    columns = sorted({key for row in rows for key in row})
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        writer.writerows(rows)


def _render_report(manifest: dict[str, Any]) -> str:
    evaluation = manifest["evaluation"]
    pooled = evaluation["pooled_metrics"]
    acc_ci = evaluation["mean_accuracy"]
    auc_ci = evaluation["mean_auc"]
    lines = [
        "# Nested Cross-Validation for Proof Selection",
        "",
        "## Protocol",
        "",
        f"- dataset: `{manifest['dataset_json']}`",
        f"- rows: {manifest['data']['rows']}",
        f"- tasks: {manifest['data']['tasks']}",
        f"- features: {manifest['data']['features']}",
        f"- outer folds: {manifest['protocol']['outer_folds']}",
        f"- inner folds: {manifest['protocol']['inner_folds']}",
        f"- repeats: {manifest['protocol']['repeats']}",
        f"- XGBoost available: {manifest['dependencies']['xgboost_available']}",
        f"- LightGBM available: {manifest['dependencies']['lightgbm_available']}",
        "",
        "## Result",
        "",
        f"- pooled accuracy: {pooled['accuracy']:.3f}",
        f"- pooled AUC: {pooled['auc']:.3f}" if pooled["auc"] is not None else "- pooled AUC: n/a",
        (
            f"- repeat accuracy: {acc_ci['mean']:.3f} ± {acc_ci['ci95']:.3f} "
            "(95% CI over repeats)"
            if acc_ci["mean"] is not None
            else "- repeat accuracy: n/a"
        ),
        (
            f"- repeat AUC: {auc_ci['mean']:.3f} ± {auc_ci['ci95']:.3f} "
            "(95% CI over repeats)"
            if auc_ci["mean"] is not None
            else "- repeat AUC: n/a"
        ),
        f"- majority baseline accuracy: {evaluation['baseline_metrics']['majority_accuracy']:.3f}",
        "",
        "## Selected Families",
        "",
        "| family | selected outer folds |",
        "|---|---:|",
    ]
    for family, count in evaluation["selected_family_counts"].items():
        lines.append(f"| `{family}` | {count} |")
    lines.extend([
        "",
        "## Selected Candidates",
        "",
        "| candidate | selected outer folds |",
        "|---|---:|",
    ])
    for candidate, count in list(evaluation["selected_candidate_counts"].items())[:15]:
        lines.append(f"| `{candidate}` | {count} |")
    lines.extend([
        "",
        "## Aggregated Top Features",
        "",
        "| rank | feature | importance |",
        "|---:|---|---:|",
    ])
    for item in evaluation["top_features"][:20]:
        lines.append(
            f"| {item['rank']} | `{item['feature']}` | {item['importance']:.4f} |"
        )
    return "\n".join(lines) + "\n"


def _slug(value: object) -> str:
    return str(value).replace(".", "p").replace("-", "m")


if __name__ == "__main__":
    main()
