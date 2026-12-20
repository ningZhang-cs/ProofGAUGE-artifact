#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import json
import math
import re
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
    ExtraTreesClassifier,
    ExtraTreesRegressor,
    HistGradientBoostingClassifier,
    HistGradientBoostingRegressor,
    RandomForestClassifier,
    RandomForestRegressor,
)
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.metrics import mean_absolute_error, r2_score, roc_auc_score
from sklearn.model_selection import GroupKFold, StratifiedGroupKFold
from sklearn.pipeline import Pipeline
from sklearn.preprocessing import StandardScaler

warnings.filterwarnings("ignore", category=FutureWarning)
warnings.filterwarnings("ignore", category=ConvergenceWarning)
warnings.filterwarnings("ignore", category=UserWarning)
warnings.filterwarnings("ignore", category=RuntimeWarning)

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(REPO / "engines/verus/src"))
import build_feature_views as fv2
from proofgauge_verus.analysis.repair_features import extract_verus_proof_text

VERUS_ROOT = REPO / "data/frozen/verus/main_run"
ROCQ_ROOT = REPO / "data/frozen/rocq"
DEFAULT_VERUS_REPAIR_DIRS = [
    "repairs",
]
DEFAULT_ROCQ_REPAIRS = ROCQ_ROOT / "repair_complete240/repair_results.json"
DEFAULT_ROCQ_LABEL_ANALYSIS = (
    ROCQ_ROOT / "analysis_complete240/pair_labels.json"
)
DEFAULT_FEATURE_DIR = REPO / "data/frozen/paper-results/features"
DEFAULT_VIEW = "full_atomic_v2"
TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*|::|==>|<=|>=|!=|&&|\|\||[{}()[\].,;:+\-*/=<>&|!]")
_ROCQ_VARIANT_BY_NAME: dict[str, Path] | None = None
_VERUS_VARIANT_BY_HASH: dict[tuple[str, str], Path] | None = None


@dataclass(frozen=True)
class EndpointSpec:
    name: str
    label: str
    unit: str


@dataclass(frozen=True)
class ModelSpec:
    name: str
    kind: str
    estimator: Any
    scale: bool = False
    gap_weight: bool = True


ENDPOINTS = [
    EndpointSpec("proof_local_edits", "Proof-local edited lines", "lines"),
    EndpointSpec("agent_tokens", "Repair tokens", "tokens"),
    EndpointSpec("elapsed_seconds", "Repair elapsed seconds", "seconds"),
    EndpointSpec("repair_rounds", "Repair turns / candidates", "count"),
]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=None)
    parser.add_argument("--repeats", type=int, default=10)
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--seed", type=int, default=20260627)
    parser.add_argument("--arms", default="verus,rocq")
    parser.add_argument("--view", default=DEFAULT_VIEW)
    parser.add_argument(
        "--feature-dir",
        type=Path,
        default=DEFAULT_FEATURE_DIR,
        help=(
            "directory containing features_verus.json and features_rocq.json; "
            "defaults to the retained paper feature view"
        ),
    )
    parser.add_argument(
        "--verus-root",
        type=Path,
        default=VERUS_ROOT,
        help="root directory for Verus pairs/repairs",
    )
    parser.add_argument(
        "--verus-repair-dirs",
        default=",".join(DEFAULT_VERUS_REPAIR_DIRS),
        help="comma-separated repair result directories under the Verus run root",
    )
    parser.add_argument("--rocq-root", type=Path, default=ROCQ_ROOT)
    parser.add_argument("--rocq-repairs", type=Path, default=DEFAULT_ROCQ_REPAIRS)
    parser.add_argument("--rocq-label-analysis", type=Path, default=DEFAULT_ROCQ_LABEL_ANALYSIS)
    parser.add_argument(
        "--models", default="", help="comma-separated subset; empty means all learned models"
    )
    args = parser.parse_args()

    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = args.output_dir or REPO / f"runs/proofgauge-v1/model-vs-cost/{stamp}"
    output_dir.mkdir(parents=True, exist_ok=True)

    datasets = load_endpoint_datasets(args)
    model_specs = model_suite(args.seed)
    if args.models.strip():
        requested = {item.strip() for item in args.models.split(",") if item.strip()}
        model_specs = [model for model in model_specs if model.name in requested]
        missing = sorted(requested - {model.name for model in model_specs})
        if missing:
            raise SystemExit(f"unknown model(s): {missing}")

    all_predictions: list[dict[str, Any]] = []
    all_metrics: list[dict[str, Any]] = []
    all_repeat_metrics: list[dict[str, Any]] = []
    endpoint_summaries: list[dict[str, Any]] = []

    arms = [item.strip() for item in args.arms.split(",") if item.strip()]
    for arm in arms:
        dataset = datasets[arm]
        print(
            f"evaluating {arm}: {len(dataset['rows'])} base rows, "
            f"{len({row['task'] for row in dataset['rows']})} tasks",
            flush=True,
        )
        for endpoint in ENDPOINTS:
            rows = endpoint_rows(dataset["rows"], endpoint.name)
            endpoint_summaries.append(endpoint_summary(arm, endpoint, rows, dataset["rows"]))
            if not enough_for_cv(rows, args.folds):
                print(
                    f"  skipping {arm}/{endpoint.name}: insufficient non-tie rows ({len(rows)})",
                    flush=True,
                )
                continue
            result = evaluate_endpoint(
                arm=arm,
                endpoint=endpoint,
                dataset=dataset,
                rows=rows,
                view=args.view,
                models=model_specs,
                repeats=args.repeats,
                folds=args.folds,
                seed=args.seed,
            )
            all_predictions.extend(result["predictions"])
            all_metrics.extend(result["metrics"])
            all_repeat_metrics.extend(result["repeat_metrics"])
            write_partial(
                output_dir,
                all_predictions,
                all_metrics,
                all_repeat_metrics,
                endpoint_summaries,
                args,
            )

    write_csv(output_dir / "endpoint_model_predictions.csv", all_predictions)
    write_csv(output_dir / "endpoint_model_metrics.csv", all_metrics)
    write_csv(output_dir / "endpoint_model_repeat_metrics.csv", all_repeat_metrics)
    write_csv(output_dir / "endpoint_coverage.csv", endpoint_summaries)
    write_csv(output_dir / "endpoint_accuracy_auc_matrix.csv", accuracy_auc_matrix(all_metrics))
    write_csv(output_dir / "endpoint_regret_matrix.csv", regret_matrix(all_metrics))

    summary = {
        "output_dir": str(output_dir),
        "protocol": (
            "Repeated task-held-out contrastive proof selection. RQ2 fixes a broad "
            "pre-repair proof+event feature representation and varies only repair-cost "
            "endpoint and model class."
        ),
        "view": args.view,
        "repeats": args.repeats,
        "folds": args.folds,
        "seed": args.seed,
        "arms": arms,
        "model_names": [model.name for model in model_specs],
        "endpoints": [endpoint.__dict__ for endpoint in ENDPOINTS],
        "coverage": endpoint_summaries,
        "top_by_arm_endpoint": top_by_arm_endpoint(all_metrics),
    }
    (output_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (output_dir / "summary.md").write_text(render_summary(summary, all_metrics), encoding="utf-8")
    print(
        json.dumps(
            {"output_dir": str(output_dir), "summary": str(output_dir / "summary.md")}, indent=2
        )
    )


def model_suite(seed: int) -> list[ModelSpec]:
    return [
        ModelSpec(
            "prob_logistic_l2",
            "classification",
            LogisticRegression(
                C=1.0, solver="liblinear", fit_intercept=False, max_iter=3000, random_state=seed
            ),
            scale=True,
        ),
        ModelSpec(
            "prob_random_forest",
            "classification",
            RandomForestClassifier(
                n_estimators=180,
                max_depth=4,
                min_samples_leaf=8,
                random_state=seed,
                n_jobs=-1,
            ),
        ),
        ModelSpec(
            "prob_extra_trees",
            "classification",
            ExtraTreesClassifier(
                n_estimators=200,
                max_depth=6,
                min_samples_leaf=5,
                random_state=seed,
                n_jobs=-1,
            ),
        ),
        ModelSpec(
            "prob_hist_gradient_boosting",
            "classification",
            HistGradientBoostingClassifier(
                max_iter=140, learning_rate=0.05, max_leaf_nodes=15, random_state=seed
            ),
        ),
        ModelSpec(
            "reg_ridge",
            "regression",
            Ridge(alpha=10.0, fit_intercept=False),
            scale=True,
            gap_weight=False,
        ),
        ModelSpec(
            "reg_random_forest",
            "regression",
            RandomForestRegressor(
                n_estimators=180,
                max_depth=4,
                min_samples_leaf=8,
                random_state=seed,
                n_jobs=-1,
            ),
            gap_weight=False,
        ),
        ModelSpec(
            "reg_extra_trees",
            "regression",
            ExtraTreesRegressor(
                n_estimators=200,
                max_depth=6,
                min_samples_leaf=5,
                random_state=seed,
                n_jobs=-1,
            ),
            gap_weight=False,
        ),
        ModelSpec(
            "reg_hist_gradient_boosting",
            "regression",
            HistGradientBoostingRegressor(
                max_iter=140, learning_rate=0.05, max_leaf_nodes=15, random_state=seed
            ),
            gap_weight=False,
        ),
    ]


def load_endpoint_datasets(args: argparse.Namespace) -> dict[str, dict[str, Any]]:
    global VERUS_ROOT, ROCQ_ROOT, _VERUS_VARIANT_BY_HASH, _ROCQ_VARIANT_BY_NAME
    VERUS_ROOT = args.verus_root.resolve()
    ROCQ_ROOT = args.rocq_root.resolve()
    _VERUS_VARIANT_BY_HASH = None
    _ROCQ_VARIANT_BY_NAME = None
    verus = read_json(args.feature_dir / "features_verus.json")
    rocq = read_json(args.feature_dir / "features_rocq.json")
    for arm, dataset in (("verus", verus), ("rocq", rocq)):
        if dataset["arm"] != arm or any(row["arm"] != arm for row in dataset["rows"]):
            raise ValueError(f"Unexpected arm in features_{arm}.json. Rebuild the feature views.")
    add_verus_endpoints(
        verus["rows"],
        repair_dirs=[item.strip() for item in args.verus_repair_dirs.split(",") if item.strip()],
    )
    add_rocq_endpoints(rocq["rows"], args.rocq_repairs, args.rocq_label_analysis)
    return {"verus": verus, "rocq": rocq}


def add_verus_endpoints(rows: list[dict[str, Any]], *, repair_dirs: list[str]) -> None:
    repair_index: dict[tuple[str, str, str], dict[str, Any]] = {}
    record_index: dict[tuple[str, str, str], dict[str, Any]] = {}
    repair_sources: dict[tuple[str, str, str], str] = {}
    token_cache: dict[str, float] = {}
    for dirname in repair_dirs:
        path = VERUS_ROOT / dirname / "repair_results.json"
        data = read_json(path)
        for record in data.get("results", []):
            key = (
                str(record.get("pair_id", "")),
                str(record.get("event_id", "")),
                str(record.get("variant", "")),
            )
            result = record.get("result") or {}
            if key not in repair_index:
                repair_index[key] = result
                record_index[key] = record
                repair_sources[key] = dirname

    for row in rows:
        row["proof_local_edits_a"] = number(row.get("label_score_a"))
        row["proof_local_edits_b"] = number(row.get("label_score_b"))
        sources = []
        for side in ["A", "B"]:
            key = (row["pair_id"], row["event_id"], side)
            result = repair_index.get(key)
            record = record_index.get(key, {})
            source = repair_sources.get(key, "")
            if source:
                sources.append(source)
            assign_endpoint(row, side, "agent_tokens", endpoint_cost_number(result, "total_tokens"))
            assign_endpoint(
                row, side, "elapsed_seconds", endpoint_cost_number(result, "total_time_seconds")
            )
            assign_endpoint(row, side, "repair_rounds", endpoint_cost_number(result, "total_turns"))
            row[f"proof_tokens_{side.lower()}"] = verus_proof_token_count(
                record.get("variant_path"), token_cache
            )
        row["endpoint_source"] = ";".join(sorted(set(sources)))


def add_rocq_endpoints(
    rows: list[dict[str, Any]], repair_path: Path, label_analysis_path: Path
) -> None:
    data = read_json(repair_path)
    repair_index = {
        (str(record["task_id"]), str(record["event_id"]), str(record["variant_id"])): record.get(
            "repair_metrics", {}
        )
        for record in data.get("repairs", [])
    }
    label_analysis = read_json(label_analysis_path)
    variant_paths = {
        (str(record["task_id"]), str(record["variant_id"])): str(record.get("variant_path", ""))
        for record in label_analysis.get("trial_rows", [])
    }
    token_cache: dict[str, float] = {}
    for row in rows:
        row["proof_local_edits_a"] = number(row.get("label_score_a"))
        row["proof_local_edits_b"] = number(row.get("label_score_b"))
        variant_a = str(row.get("variant_a") or "agent_sample_01")
        variant_b = str(row.get("variant_b") or "agent_sample_02")
        for side, variant_id in [("A", variant_a), ("B", variant_b)]:
            metrics = repair_index.get((row["task"], row["event_id"], variant_id), {})
            assign_endpoint(
                row, side, "agent_tokens", endpoint_cost_number(metrics, "agent_tokens_used")
            )
            assign_endpoint(
                row, side, "elapsed_seconds", endpoint_cost_number(metrics, "agent_elapsed_seconds")
            )
            rounds = endpoint_cost_number(metrics, "total_turns")
            if not math.isfinite(rounds):
                rounds = endpoint_cost_number(metrics, "candidate_count")
            assign_endpoint(row, side, "repair_rounds", rounds)
            row[f"proof_tokens_{side.lower()}"] = rocq_proof_token_count(
                variant_paths.get((row["task"], variant_id)), token_cache
            )
        row["endpoint_source"] = str(repair_path)


def assign_endpoint(row: dict[str, Any], side: str, endpoint: str, value: float) -> None:
    row[f"{endpoint}_{side.lower()}"] = value


def endpoint_rows(rows: list[dict[str, Any]], endpoint_name: str) -> list[dict[str, Any]]:
    output = []
    for index, row in enumerate(rows):
        cost_a = number(row.get(f"{endpoint_name}_a"), default=math.nan)
        cost_b = number(row.get(f"{endpoint_name}_b"), default=math.nan)
        if not math.isfinite(cost_a) or not math.isfinite(cost_b):
            continue
        if cost_a == cost_b:
            continue
        copied = dict(row)
        copied["row_index"] = index
        copied["endpoint_cost_a"] = cost_a
        copied["endpoint_cost_b"] = cost_b
        output.append(copied)
    return output


def enough_for_cv(rows: list[dict[str, Any]], folds: int) -> bool:
    if len(rows) < 10:
        return False
    labels = [int(row["endpoint_cost_a"] < row["endpoint_cost_b"]) for row in rows]
    groups = {row["task"] for row in rows}
    counts = Counter(labels)
    return len(groups) >= 2 and len(counts) == 2 and min(counts.values()) >= min(2, folds)


def endpoint_summary(
    arm: str,
    endpoint: EndpointSpec,
    rows: list[dict[str, Any]],
    base_rows: list[dict[str, Any]],
) -> dict[str, Any]:
    costs_a = [number(row.get(f"{endpoint.name}_a"), default=math.nan) for row in base_rows]
    costs_b = [number(row.get(f"{endpoint.name}_b"), default=math.nan) for row in base_rows]
    finite_pairs = [
        (a, b) for a, b in zip(costs_a, costs_b) if math.isfinite(a) and math.isfinite(b)
    ]
    non_tie_pairs = [(a, b) for a, b in finite_pairs if a != b]
    label_counts = Counter(int(a < b) for a, b in non_tie_pairs)
    gaps = [abs(a - b) for a, b in finite_pairs]
    return {
        "arm": arm,
        "endpoint": endpoint.name,
        "label": endpoint.label,
        "unit": endpoint.unit,
        "base_rows": len(base_rows),
        "finite_pairs": len(finite_pairs),
        "non_tie_rows": len(non_tie_pairs),
        "tie_rows": len(finite_pairs) - len(non_tie_pairs),
        "missing_rows": len(base_rows) - len(finite_pairs),
        "tasks": len({row["task"] for row in rows}),
        "a_lower": label_counts.get(1, 0),
        "b_lower": label_counts.get(0, 0),
        "mean_abs_gap": float(np.mean(gaps)) if gaps else math.nan,
        "median_abs_gap": float(np.median(gaps)) if gaps else math.nan,
    }


def evaluate_endpoint(
    *,
    arm: str,
    endpoint: EndpointSpec,
    dataset: dict[str, Any],
    rows: list[dict[str, Any]],
    view: str,
    models: list[ModelSpec],
    repeats: int,
    folds: int,
    seed: int,
) -> dict[str, Any]:
    y_label = np.asarray([int(cost_a(row) < cost_b(row)) for row in rows], dtype=int)
    y_gap = np.asarray([signed_log_gap(row) for row in rows], dtype=float)
    groups = np.asarray([f"{arm}::{row['task']}" for row in rows])
    x, feature_names = contrastive_matrix(rows, dataset["feature_views"].get(view, []))
    predictions: list[dict[str, Any]] = []
    repeat_metrics: list[dict[str, Any]] = []

    for repeat in range(repeats):
        splitter = make_splitter(y_label, groups, folds, seed + repeat * 997)
        for fold, (train_idx, test_idx) in enumerate(splitter.split(x, y_label, groups)):
            add_baseline_predictions(
                arm=arm,
                endpoint=endpoint,
                view=view,
                repeat=repeat,
                fold=fold,
                rows=rows,
                test_idx=test_idx,
                out=predictions,
            )
            for model in models:
                scores = fit_predict_scores(model, x, y_label, y_gap, rows, train_idx, test_idx)
                threshold = 0.5 if model.kind == "classification" else 0.0
                for score, row_index in zip(scores, test_idx.tolist()):
                    row = rows[int(row_index)]
                    choose_a = bool(float(score) > threshold)
                    predictions.append(
                        prediction_record(
                            arm=arm,
                            endpoint=endpoint,
                            view=view,
                            model=model.name,
                            model_kind=model.kind,
                            repeat=repeat,
                            fold=fold,
                            row_index=int(row_index),
                            row=row,
                            choose_a=choose_a,
                            score=float(score),
                            features=len(feature_names),
                        )
                    )
        print(f"  {arm}/{endpoint.name}: repeat {repeat + 1}/{repeats} complete", flush=True)

    metrics = aggregate_metrics(predictions, arm=arm, endpoint=endpoint.name)
    for (model, repeat), items in sorted(group_by(predictions, "model", "repeat").items()):
        repeat_metrics.append(
            {
                "arm": arm,
                "endpoint": endpoint.name,
                "endpoint_label": endpoint.label,
                "model": model,
                "repeat": repeat,
                **metric_block(items),
            }
        )
    return {"predictions": predictions, "metrics": metrics, "repeat_metrics": repeat_metrics}


def contrastive_matrix(
    rows: list[dict[str, Any]], feature_names: list[str]
) -> tuple[np.ndarray, list[str]]:
    delta_features = [name for name in feature_names if name.startswith("delta_")]
    event_features = [name for name in feature_names if name.startswith("event_type_")]
    base = np.asarray(
        [[number(row.get(name)) for name in delta_features] for row in rows], dtype=float
    )
    names = list(delta_features)
    if event_features and delta_features:
        events = np.asarray(
            [[number(row.get(name)) for name in event_features] for row in rows], dtype=float
        )
        chunks = [base]
        for event_index, event_name in enumerate(event_features):
            chunks.append(base * events[:, [event_index]])
            names.extend([f"{event_name}*{name}" for name in delta_features])
        base = np.concatenate(chunks, axis=1)
    return base, names


def fit_predict_scores(
    model: ModelSpec,
    x: np.ndarray,
    y_label: np.ndarray,
    y_gap: np.ndarray,
    rows: list[dict[str, Any]],
    train_idx: np.ndarray,
    test_idx: np.ndarray,
) -> np.ndarray:
    x_train = x[train_idx]
    x_test = x[test_idx]
    if model.kind == "classification":
        y_train = y_label[train_idx]
        if len(set(y_train.tolist())) < 2:
            return np.full(len(test_idx), float(np.mean(y_train)))
        reverse_y = 1 - y_train
    else:
        y_train = y_gap[train_idx]
        reverse_y = -y_train

    augmented_x = np.vstack([x_train, -x_train])
    augmented_y = np.concatenate([y_train, reverse_y])
    weights = None
    if model.gap_weight:
        base_weights = np.asarray(
            [
                math.sqrt(abs(cost_a(rows[int(index)]) - cost_b(rows[int(index)])))
                for index in train_idx
            ],
            dtype=float,
        )
        mean_weight = float(np.mean(base_weights))
        if mean_weight > 0.0:
            base_weights = base_weights / mean_weight
        weights = np.concatenate([base_weights, base_weights])

    pipeline = build_pipeline(model)
    if weights is None:
        pipeline.fit(augmented_x, augmented_y)
    else:
        try:
            pipeline.fit(augmented_x, augmented_y, model__sample_weight=weights)
        except TypeError:
            pipeline.fit(augmented_x, augmented_y)

    if model.kind == "classification":
        if hasattr(pipeline, "predict_proba"):
            return np.asarray(pipeline.predict_proba(x_test)[:, 1], dtype=float)
        if hasattr(pipeline, "decision_function"):
            score = np.asarray(pipeline.decision_function(x_test), dtype=float)
            return 1.0 / (1.0 + np.exp(-score))
        return np.asarray(pipeline.predict(x_test), dtype=float)
    return np.asarray(pipeline.predict(x_test), dtype=float)


def build_pipeline(model: ModelSpec) -> Pipeline:
    steps: list[tuple[str, Any]] = []
    if model.scale:
        steps.append(("scale", StandardScaler()))
    steps.append(("model", clone(model.estimator)))
    return Pipeline(steps)


def add_baseline_predictions(
    *,
    arm: str,
    endpoint: EndpointSpec,
    view: str,
    repeat: int,
    fold: int,
    rows: list[dict[str, Any]],
    test_idx: np.ndarray,
    out: list[dict[str, Any]],
) -> None:
    for row_index in test_idx.tolist():
        row = rows[int(row_index)]
        ca = cost_a(row)
        cb = cost_b(row)
        out.append(
            prediction_record(
                arm=arm,
                endpoint=endpoint,
                view=view,
                model="random_expected",
                model_kind="baseline",
                repeat=repeat,
                fold=fold,
                row_index=int(row_index),
                row=row,
                choose_a=None,
                score=0.5,
                features=0,
                selected_cost=(ca + cb) / 2.0,
                pred_a_better=-1,
            )
        )
        choose_a, score = shorter_policy(row, int(row_index))
        out.append(
            prediction_record(
                arm=arm,
                endpoint=endpoint,
                view=view,
                model="choose_fewer_proof_tokens",
                model_kind="baseline",
                repeat=repeat,
                fold=fold,
                row_index=int(row_index),
                row=row,
                choose_a=choose_a,
                score=score,
                features=0,
            )
        )
        out.append(
            prediction_record(
                arm=arm,
                endpoint=endpoint,
                view=view,
                model="oracle",
                model_kind="baseline",
                repeat=repeat,
                fold=fold,
                row_index=int(row_index),
                row=row,
                choose_a=ca < cb,
                score=float(ca < cb),
                features=0,
            )
        )


def prediction_record(
    *,
    arm: str,
    endpoint: EndpointSpec,
    view: str,
    model: str,
    model_kind: str,
    repeat: int,
    fold: int,
    row_index: int,
    row: dict[str, Any],
    choose_a: bool | None,
    score: float,
    features: int,
    selected_cost: float | None = None,
    pred_a_better: int | None = None,
) -> dict[str, Any]:
    ca = cost_a(row)
    cb = cost_b(row)
    if selected_cost is None:
        selected_cost = ca if choose_a else cb
    if pred_a_better is None:
        pred_a_better = int(bool(choose_a))
    return {
        "arm": arm,
        "endpoint": endpoint.name,
        "endpoint_label": endpoint.label,
        "endpoint_unit": endpoint.unit,
        "view": view,
        "model": model,
        "model_kind": model_kind,
        "repeat": repeat,
        "fold": fold,
        "row_index": row_index,
        "base_row_index": row.get("row_index", row_index),
        "task": row.get("task", ""),
        "event_id": row.get("event_id", ""),
        "event_type": row.get("event_type", ""),
        "pair_id": row.get("pair_id", ""),
        "features": features,
        "cost_a": ca,
        "cost_b": cb,
        "oracle_cost": min(ca, cb),
        "random_cost": (ca + cb) / 2.0,
        "selected_cost": selected_cost,
        "label_a_better": int(ca < cb),
        "pred_a_better": pred_a_better,
        "score": score,
        "signed_log_gap": signed_log_gap(row),
        "endpoint_source": row.get("endpoint_source", ""),
    }


def shorter_policy(row: dict[str, Any], row_index: int) -> tuple[bool, float]:
    tokens_a = number(row.get("proof_tokens_a"), default=math.nan)
    tokens_b = number(row.get("proof_tokens_b"), default=math.nan)
    if math.isfinite(tokens_a) and math.isfinite(tokens_b):
        if tokens_a < tokens_b:
            return True, tokens_b - tokens_a
        if tokens_b < tokens_a:
            return False, tokens_b - tokens_a
    choose_a = bool(row_index % 2 == 0)
    return choose_a, 0.0


def verus_proof_token_count(path_value: Any, cache: dict[str, float]) -> float:
    path = str(path_value or "")
    if not path:
        return math.nan
    if path in cache:
        return cache[path]
    file_path = resolve_verus_variant_path(path)
    if not file_path.is_file():
        cache[path] = math.nan
        return math.nan
    text = file_path.read_text(encoding="utf-8", errors="ignore")
    proof_text = extract_verus_proofish_text(strip_rust_comments(text))
    cache[path] = float(len(TOKEN_RE.findall(proof_text)))
    return cache[path]


def rocq_proof_token_count(path_value: Any, cache: dict[str, float]) -> float:
    path = str(path_value or "")
    if not path:
        return math.nan
    if path in cache:
        return cache[path]
    file_path = resolve_rocq_variant_path(path)
    if not file_path.is_file():
        cache[path] = math.nan
        return math.nan
    text = file_path.read_text(encoding="utf-8", errors="ignore")
    proof_text = fv2.extract_rocq_proof_text(strip_rocq_comments(text))
    cache[path] = float(len(TOKEN_RE.findall(proof_text)))
    return cache[path]


def resolve_verus_variant_path(path_value: str) -> Path:
    file_path = Path(path_value)
    if not file_path.is_absolute():
        file_path = REPO / file_path
    if file_path.is_file():
        return file_path

    parts = Path(path_value).parts
    try:
        variant_name = parts[-1]
        pair_hash = Path(path_value).parent.name.rsplit("_", 1)[-1]
    except IndexError:
        return file_path

    return verus_variant_by_hash().get((pair_hash, variant_name), file_path)


def resolve_rocq_variant_path(path_value: str) -> Path:
    file_path = Path(path_value)
    if not file_path.is_absolute():
        file_path = REPO / file_path
    if file_path.is_file():
        return file_path

    return rocq_variant_by_name().get(Path(path_value).name, file_path)


def rocq_variant_by_name() -> dict[str, Path]:
    global _ROCQ_VARIANT_BY_NAME
    if _ROCQ_VARIANT_BY_NAME is None:
        _ROCQ_VARIANT_BY_NAME = {
            path.name: path for path in (ROCQ_ROOT / "rq1_agent/variants").glob("*.v")
        }
    return _ROCQ_VARIANT_BY_NAME


def verus_variant_by_hash() -> dict[tuple[str, str], Path]:
    global _VERUS_VARIANT_BY_HASH
    if _VERUS_VARIANT_BY_HASH is None:
        index: dict[tuple[str, str], Path] = {}
        for path in (VERUS_ROOT / "pairs").glob("*/variant_*.rs"):
            pair_hash = path.parent.name.rsplit("_", 1)[-1]
            key = (pair_hash, path.name)
            if key in index and index[key].read_bytes() != path.read_bytes():
                raise ValueError(f"Ambiguous Verus proof identifier: {key}")
            index[key] = path
        _VERUS_VARIANT_BY_HASH = index
    return _VERUS_VARIANT_BY_HASH


def strip_rust_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.DOTALL)
    return re.sub(r"//.*", " ", text)


def strip_rocq_comments(text: str) -> str:
    return re.sub(r"\(\*.*?\*\)", " ", text, flags=re.DOTALL)


def extract_verus_proofish_text(text: str) -> str:
    return extract_verus_proof_text(text)


def aggregate_metrics(
    predictions: list[dict[str, Any]], *, arm: str, endpoint: str
) -> list[dict[str, Any]]:
    output = []
    for (model,), items in sorted(group_by(predictions, "model").items()):
        output.append(
            {
                "arm": arm,
                "endpoint": endpoint,
                "endpoint_label": items[0]["endpoint_label"],
                "endpoint_unit": items[0]["endpoint_unit"],
                "model": model,
                "view": items[0]["view"],
                **metric_block(items),
            }
        )
    return sorted(
        output,
        key=lambda row: (row["arm"], row["endpoint"], row["mean_selected_cost"], row["model"]),
    )


def metric_block(rows: list[dict[str, Any]]) -> dict[str, Any]:
    selected = np.asarray([float(row["selected_cost"]) for row in rows], dtype=float)
    random = np.asarray([float(row["random_cost"]) for row in rows], dtype=float)
    oracle = np.asarray([float(row["oracle_cost"]) for row in rows], dtype=float)
    labels = np.asarray([int(row["label_a_better"]) for row in rows], dtype=int)
    scores = np.asarray([float(row["score"]) for row in rows], dtype=float)
    mean_random = float(np.mean(random))
    mean_oracle = float(np.mean(oracle))
    mean_selected = float(np.mean(selected))
    random_regret = mean_random - mean_oracle
    regret = mean_selected - mean_oracle
    if rows and rows[0]["model"] == "random_expected":
        accuracy = 0.5
        auc = 0.5
    else:
        accuracy = float(np.mean(selected == oracle))
        try:
            auc = (
                float(roc_auc_score(labels, scores)) if len(set(labels.tolist())) == 2 else math.nan
            )
        except Exception:
            auc = math.nan
    mae = math.nan
    r2 = math.nan
    if rows and rows[0]["model_kind"] == "regression":
        signed_gap = np.asarray([float(row["signed_log_gap"]) for row in rows], dtype=float)
        try:
            mae = float(mean_absolute_error(signed_gap, scores))
            r2 = float(r2_score(signed_gap, scores))
        except Exception:
            pass
    return {
        "rows": len(rows),
        "unique_rows": len({(row["arm"], row["endpoint"], row["base_row_index"]) for row in rows}),
        "tasks": len({f"{row['arm']}::{row['task']}" for row in rows}),
        "features": int(rows[0]["features"]) if rows else 0,
        "kind": rows[0]["model_kind"] if rows else "",
        "mean_selected_cost": mean_selected,
        "mean_random_cost": mean_random,
        "mean_oracle_cost": mean_oracle,
        "mean_regret": regret,
        "regret_reduction_vs_random": safe_div(random_regret - regret, random_regret),
        "pairwise_choice_accuracy": accuracy,
        "auc": auc,
        "mae_signed_log_gap": mae,
        "r2_signed_log_gap": r2,
    }


def make_splitter(y: np.ndarray, groups: np.ndarray, folds: int, seed: int):
    counts = Counter(y.tolist())
    split_count = min(folds, len(set(groups.tolist())), min(counts.values()))
    if split_count >= 2:
        return StratifiedGroupKFold(n_splits=split_count, shuffle=True, random_state=seed)
    return GroupKFold(n_splits=min(2, len(set(groups.tolist()))))


def top_by_arm_endpoint(metrics: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    output = {}
    for (arm, endpoint), items in group_by(metrics, "arm", "endpoint").items():
        visible = [row for row in items if row["model"] != "oracle"]
        output[f"{arm}/{endpoint}"] = sorted(visible, key=lambda row: row["mean_selected_cost"])[:8]
    return output


def accuracy_auc_matrix(metrics: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for row in metrics:
        if row["model"] == "oracle":
            continue
        rows.append(
            {
                "arm": row["arm"],
                "model": row["model"],
                "endpoint": row["endpoint"],
                "unique_rows": row["unique_rows"],
                "accuracy": row["pairwise_choice_accuracy"],
                "auc": row["auc"],
                "accuracy_auc": f"{row['pairwise_choice_accuracy']:.3f}/{row['auc']:.3f}"
                if math.isfinite(float(row["auc"]))
                else f"{row['pairwise_choice_accuracy']:.3f}/--",
            }
        )
    return sorted(rows, key=lambda item: (item["arm"], item["model"], item["endpoint"]))


def regret_matrix(metrics: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for row in metrics:
        if row["model"] == "oracle":
            continue
        rows.append(
            {
                "arm": row["arm"],
                "model": row["model"],
                "endpoint": row["endpoint"],
                "unique_rows": row["unique_rows"],
                "mean_selected_cost": row["mean_selected_cost"],
                "mean_oracle_cost": row["mean_oracle_cost"],
                "mean_regret": row["mean_regret"],
                "regret_reduction_vs_random": row["regret_reduction_vs_random"],
            }
        )
    return sorted(rows, key=lambda item: (item["arm"], item["model"], item["endpoint"]))


def render_summary(summary: dict[str, Any], metrics: list[dict[str, Any]]) -> str:
    lines = ["# Endpoint Model Comparison", ""]
    lines.append(f"- protocol: {summary['protocol']}")
    lines.append(f"- view: `{summary['view']}`")
    lines.append(f"- repeats: {summary['repeats']} x {summary['folds']} task-held-out")
    lines.append("")
    lines.append("## Endpoint Coverage")
    lines.append(
        "| arm | endpoint | finite | non-tie | ties | missing | tasks | A lower | B lower | median gap |"
    )
    lines.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for row in summary["coverage"]:
        lines.append(
            f"| {row['arm']} | {row['endpoint']} | {row['finite_pairs']} | {row['non_tie_rows']} | "
            f"{row['tie_rows']} | {row['missing_rows']} | {row['tasks']} | {row['a_lower']} | "
            f"{row['b_lower']} | {fmt(row['median_abs_gap'])} |"
        )
    lines.append("")
    for arm in sorted({row["arm"] for row in metrics}):
        lines.append(f"## {arm}")
        for endpoint in sorted({row["endpoint"] for row in metrics if row["arm"] == arm}):
            lines.append(f"### {endpoint}")
            lines.append("| model | kind | rows | cost | regret red. | acc | AUC | MAE | R2 |")
            lines.append("|---|---|---:|---:|---:|---:|---:|---:|---:|")
            items = [
                row
                for row in metrics
                if row["arm"] == arm and row["endpoint"] == endpoint and row["model"] != "oracle"
            ]
            for row in sorted(items, key=lambda item: item["mean_selected_cost"]):
                lines.append(
                    f"| {row['model']} | {row['kind']} | {row['unique_rows']} | "
                    f"{fmt(row['mean_selected_cost'])} | {fmt(row['regret_reduction_vs_random'])} | "
                    f"{fmt(row['pairwise_choice_accuracy'])} | {fmt(row['auc'])} | "
                    f"{fmt(row['mae_signed_log_gap'])} | {fmt(row['r2_signed_log_gap'])} |"
                )
            lines.append("")
    lines.append("## Files")
    lines.append(f"- metrics: `{summary['output_dir']}/endpoint_model_metrics.csv`")
    lines.append(f"- predictions: `{summary['output_dir']}/endpoint_model_predictions.csv`")
    lines.append(f"- coverage: `{summary['output_dir']}/endpoint_coverage.csv`")
    lines.append(
        f"- accuracy/AUC matrix: `{summary['output_dir']}/endpoint_accuracy_auc_matrix.csv`"
    )
    return "\n".join(lines) + "\n"


def write_partial(
    output_dir: Path,
    predictions: list[dict[str, Any]],
    metrics: list[dict[str, Any]],
    repeat_metrics: list[dict[str, Any]],
    endpoint_summaries: list[dict[str, Any]],
    args: argparse.Namespace,
) -> None:
    write_csv(output_dir / "endpoint_model_predictions.partial.csv", predictions)
    write_csv(output_dir / "endpoint_model_metrics.partial.csv", metrics)
    write_csv(output_dir / "endpoint_model_repeat_metrics.partial.csv", repeat_metrics)
    write_csv(output_dir / "endpoint_coverage.partial.csv", endpoint_summaries)
    partial = {
        "partial": True,
        "output_dir": str(output_dir),
        "repeats": args.repeats,
        "folds": args.folds,
        "view": args.view,
    }
    (output_dir / "summary.partial.json").write_text(
        json.dumps(partial, indent=2), encoding="utf-8"
    )


def group_by(rows: list[dict[str, Any]], *keys: str) -> dict[tuple[Any, ...], list[dict[str, Any]]]:
    output: dict[tuple[Any, ...], list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        output[tuple(row[key] for key in keys)].append(row)
    return output


def cost_a(row: dict[str, Any]) -> float:
    return float(row["endpoint_cost_a"])


def cost_b(row: dict[str, Any]) -> float:
    return float(row["endpoint_cost_b"])


def signed_log_gap(row: dict[str, Any]) -> float:
    return math.log1p(cost_b(row)) - math.log1p(cost_a(row))


def endpoint_cost_number(data: dict[str, Any] | None, key: str) -> float:
    if not data:
        return math.nan
    value = number(data.get(key), default=math.nan)
    if not math.isfinite(value):
        return math.nan
    survived = (
        data.get("pre_repair_success") is True
        or data.get("token_source") == "pre_repair_survived"
        or (data.get("pre_repair_failed") is False and data.get("agent_ran") is False)
    )
    if survived:
        return value if value >= 0 else math.nan
    return value if value > 0 else math.nan


def positive_number(data: dict[str, Any] | None, key: str) -> float:
    if not data:
        return math.nan
    value = number(data.get(key), default=math.nan)
    if not math.isfinite(value) or value <= 0:
        return math.nan
    return value


def number(value: Any, default: float = 0.0) -> float:
    try:
        if value is None or value == "":
            return default
        return float(value)
    except Exception:
        return default


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    fieldnames = sorted({key for row in rows for key in row})
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)


def safe_div(numerator: float, denominator: float) -> float:
    return numerator / denominator if denominator else math.nan


def fmt(value: Any) -> str:
    try:
        number_value = float(value)
    except Exception:
        return "--"
    if not math.isfinite(number_value):
        return "--"
    return f"{number_value:.3f}"


if __name__ == "__main__":
    main()
