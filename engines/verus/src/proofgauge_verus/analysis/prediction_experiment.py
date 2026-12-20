from __future__ import annotations

import csv
import json
import math
import random
import statistics
from collections import Counter
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from proofgauge_verus.analysis.repair_features import (
    MIXED_OR_DERIVED_INPUT_DENYLIST,
    OUTCOME_LEAKAGE_DENYLIST,
    build_repair_dataset,
)
from proofgauge_verus.analysis.experiment_audit import FeatureSchemaAuditor

FEATURE_GROUP_RULES: dict[str, tuple[str, ...]] = {
    "size_layout": (
        "total_lines",
        "nonempty_lines",
        "comment_lines",
        "exec_lines",
        "proof_lines",
        "max_proof_block_lines",
        "proof_block_count",
        "by_block_count",
    ),
    "contract_structure": (
        "exec_fn_count",
        "spec_fn_count",
        "proof_fn_count",
        "requires_count",
        "ensures_count",
        "decreases_count",
        "invariant_count",
        "loop_count",
        "max_loop_depth",
        "has_nested_loops",
    ),
    "proof_scaffold": (
        "assert_count_precise",
        "assert_by_count",
        "lemma_call_count",
        "reveal_count",
        "broadcast_use_count",
        "calc_count",
        "choose_count",
        "ghost_var_count",
        "tracked_count",
        "opens_invariants_count",
    ),
    "smt_surface": (
        "forall_count",
        "exists_count",
        "trigger_count",
        "subrange_count",
        "take_count",
        "skip_count",
        "extensional_eq_count",
        "nonlinear_arith_count",
        "rlimit_attr_count",
    ),
    "dependency_escape": (
        "external_body_count",
        "macro_rules_count",
        "trait_decl_count",
        "impl_count",
        "assume_count",
        "admit_count",
        "todo_count",
        "unimplemented_count",
        "assert_false_count",
    ),
    "pre_verifier": (
        "pre_verification_time_ms",
        "pre_smt_time_ms",
        "pre_rlimit_count",
    ),
    "event_interaction": (
        "affected_symbol_in_",
        "old_literal_in_",
        "new_literal_in_",
        "literal_hit_",
        "old_literal_hit_",
        "new_literal_hit_",
        "change_token_hit_",
        "anchor_change_token_",
        "explicit_anchor_count",
        "relevant_anchor_count",
        "relevant_",
        "parameterized_",
        "reusable_",
        "qualified_lemma_call",
        "lemma_call_argument",
        "proof_contract_argument",
        "affected_function_",
        "magic_literal_anchor_count",
        "relevant_magic_literal_anchor_count",
        "low_level_anchor_count",
        "relevant_low_level_anchor_count",
        "low_level_assert_anchor_count",
        "opaque_automation_anchor_count",
        "relevant_opaque_automation_anchor_count",
        "nonlinear_arith_anchor_count",
        "relevant_nonlinear_arith_anchor_count",
        "assert_by_compute_only",
        "assert_by_nonlinear_arith",
        "assert_by_bit_vector",
        "empty_by_block_anchor_count",
        "reveal_with_fuel_anchor_count",
        "anchor_extensional_eq_count",
        "anchor_quantifier_count",
        "anchor_sequence_op_count",
        "anchor_arithmetic_op_count",
    ),
}


@dataclass(frozen=True)
class PredictionExperimentConfig:
    repair_results_path: Path
    pairs_path: Path
    output_dir: Path
    tag: str = "main"
    seed: int = 31
    folds: int = 5
    permutations: int = 100
    max_rows: int | None = None
    top_k_values: tuple[int, ...] = (4, 8, 12, 20)
    l1_values: tuple[float, ...] = (0.0, 0.001)
    l2_values: tuple[float, ...] = (0.01, 0.1, 1.0)
    steps: int = 240
    lr: float = 0.08


@dataclass(frozen=True)
class ModelProposal:
    proposal_id: str
    family: str
    feature_groups: tuple[str, ...]
    top_k: int | None = None
    l1: float = 0.0
    l2: float = 0.1
    steps: int = 240
    lr: float = 0.08
    note: str = ""


@dataclass(frozen=True)
class Fold:
    fold_id: int
    train_tasks: list[str]
    test_tasks: list[str]


@dataclass(frozen=True)
class PredictionExperimentResult:
    manifest: dict[str, Any]
    dataset_audit: dict[str, Any]
    split_manifest: dict[str, Any]
    proposals: list[dict[str, Any]]
    evaluations: list[dict[str, Any]]
    best_result: dict[str, Any] | None
    permutation: dict[str, Any]
    ab_flip: dict[str, Any]
    output_paths: dict[str, str] = field(default_factory=dict)


class FeatureBank:
    def __init__(
        self,
        feature_names: list[str],
        group_rules: dict[str, tuple[str, ...]] | None = None,
    ) -> None:
        self.feature_names = sorted(feature_names)
        self.group_rules = group_rules or FEATURE_GROUP_RULES
        self.by_group = self._build_groups()

    def features_for_groups(self, groups: tuple[str, ...]) -> list[str]:
        if groups == ("all",):
            return self.feature_names[:]
        selected: set[str] = set()
        for group in groups:
            selected.update(self.by_group.get(group, []))
        return sorted(selected)

    def group_summary(self) -> dict[str, Any]:
        return {
            group: {
                "feature_count": len(features),
                "features": features,
            }
            for group, features in self.by_group.items()
        }

    def _build_groups(self) -> dict[str, list[str]]:
        grouped: dict[str, list[str]] = {group: [] for group in self.group_rules}
        grouped["other"] = []
        for feature in self.feature_names:
            bare = feature.removeprefix("delta_")
            matched = False
            for group, tokens in self.group_rules.items():
                if any(bare == token or bare.startswith(token) for token in tokens):
                    grouped[group].append(feature)
                    matched = True
            if not matched:
                grouped["other"].append(feature)
        return {group: sorted(features) for group, features in grouped.items()}


class TaskHeldOutSplitManager:
    def __init__(self, *, folds: int = 5, seed: int = 31) -> None:
        self.folds = max(2, folds)
        self.seed = seed

    def split(self, rows: list[dict[str, Any]]) -> list[Fold]:
        tasks = sorted({str(row["task"]) for row in rows})
        if len(tasks) < 2:
            raise ValueError("Need at least two tasks for task-held-out evaluation.")
        rng = random.Random(self.seed)
        shuffled = tasks[:]
        rng.shuffle(shuffled)
        fold_count = min(self.folds, len(shuffled))
        buckets = [[] for _ in range(fold_count)]
        for index, task in enumerate(shuffled):
            buckets[index % fold_count].append(task)
        folds = []
        all_tasks = set(shuffled)
        for index, test_tasks in enumerate(buckets):
            test = sorted(test_tasks)
            train = sorted(all_tasks - set(test))
            folds.append(Fold(fold_id=index, train_tasks=train, test_tasks=test))
        return folds


class ProposalGenerator:
    def __init__(self, config: PredictionExperimentConfig) -> None:
        self.config = config

    def generate(self, bank: FeatureBank) -> list[ModelProposal]:
        proposals: list[ModelProposal] = []
        groups = [
            ("size_layout",),
            ("proof_scaffold",),
            ("smt_surface",),
            ("event_interaction",),
            ("size_layout", "proof_scaffold"),
            ("proof_scaffold", "smt_surface", "event_interaction"),
            ("all",),
        ]
        for group_tuple in groups:
            if not bank.features_for_groups(group_tuple):
                continue
            group_name = "_".join(group_tuple)
            for top_k in self.config.top_k_values:
                for l1 in self.config.l1_values:
                    for l2 in self.config.l2_values:
                        proposals.append(
                            ModelProposal(
                                proposal_id=(
                                    f"logreg_{group_name}_top{top_k}_"
                                    f"l1{_slug_float(l1)}_l2{_slug_float(l2)}"
                                ),
                                family="regularized_logistic",
                                feature_groups=group_tuple,
                                top_k=top_k,
                                l1=l1,
                                l2=l2,
                                steps=self.config.steps,
                                lr=self.config.lr,
                                note="deterministic proposal over atomic feature groups",
                            )
                        )
        return proposals


class RegularizedLogisticRanker:
    def __init__(self, proposal: ModelProposal, feature_names: list[str]) -> None:
        self.proposal = proposal
        self.feature_names = feature_names
        self.selected_features: list[str] = []
        self.stds: list[float] = []
        self.weights: list[float] = []

    def fit(self, rows: list[dict[str, Any]]) -> None:
        selected = _select_train_features(rows, self.feature_names, self.proposal.top_k)
        self.selected_features = selected
        self.stds = [_feature_std(rows, feature) for feature in selected]
        self.weights = [0.0 for _ in selected]
        if not selected:
            return
        vectors = [self._vector(row) for row in rows]
        labels = [1 if row["label_a_better"] else -1 for row in rows]
        for _ in range(self.proposal.steps):
            grad = [self.proposal.l2 * weight for weight in self.weights]
            for vector, label in zip(vectors, labels, strict=True):
                z = sum(
                    weight * value
                    for weight, value in zip(self.weights, vector, strict=True)
                )
                factor = -label / (1.0 + math.exp(max(-50.0, min(50.0, label * z))))
                for index, value in enumerate(vector):
                    grad[index] += factor * value / len(vectors)
            for index, value in enumerate(grad):
                updated = self.weights[index] - self.proposal.lr * value
                self.weights[index] = _soft_threshold(
                    updated,
                    self.proposal.lr * self.proposal.l1,
                )

    def score(self, row: dict[str, Any]) -> float:
        return sum(
            weight * value
            for weight, value in zip(self.weights, self._vector(row), strict=True)
        )

    def predict(self, row: dict[str, Any]) -> int:
        return int(self.score(row) > 0)

    def coefficients(self) -> list[dict[str, Any]]:
        return [
            {"feature": feature, "weight": weight, "abs_weight": abs(weight)}
            for feature, weight in zip(self.selected_features, self.weights, strict=True)
        ]

    def _vector(self, row: dict[str, Any]) -> list[float]:
        return [
            _feature_number(row.get(feature)) / std
            for feature, std in zip(self.selected_features, self.stds, strict=True)
        ]


class ModelEvaluator:
    def __init__(self, rows: list[dict[str, Any]], folds: list[Fold]) -> None:
        self.rows = rows
        self.folds = folds

    def evaluate(self, proposal: ModelProposal, feature_names: list[str]) -> dict[str, Any]:
        predictions: list[dict[str, Any]] = []
        coefficient_totals: Counter[str] = Counter()
        selected_counter: Counter[str] = Counter()
        for fold in self.folds:
            train = [row for row in self.rows if str(row["task"]) in set(fold.train_tasks)]
            test = [row for row in self.rows if str(row["task"]) in set(fold.test_tasks)]
            model = RegularizedLogisticRanker(proposal, feature_names)
            model.fit(train)
            selected_counter.update(model.selected_features)
            for coefficient in model.coefficients():
                coefficient_totals[coefficient["feature"]] += float(
                    coefficient["abs_weight"]
                )
            for row in test:
                score = model.score(row)
                predictions.append({
                    "proposal_id": proposal.proposal_id,
                    "fold_id": fold.fold_id,
                    "task": row["task"],
                    "pair_id": row["pair_id"],
                    "event_id": row["event_id"],
                    "label": int(row["label_a_better"]),
                    "score": score,
                    "prediction": int(score > 0),
                    "correct": int(int(score > 0) == int(row["label_a_better"])),
                })
        metrics = _classification_metrics(predictions)
        return {
            "proposal": asdict(proposal),
            "feature_count": len(feature_names),
            "selected_feature_frequency": selected_counter.most_common(20),
            "top_coefficients": [
                {"feature": feature, "importance": value}
                for feature, value in coefficient_totals.most_common(20)
            ],
            "metrics": metrics,
            "predictions": predictions,
        }


class PredictionExperimentRunner:
    def run(self, config: PredictionExperimentConfig) -> PredictionExperimentResult:
        dataset = build_repair_dataset(config.repair_results_path, config.pairs_path)
        rows = self._limit_rows(dataset.rows, config)
        if len(rows) < 2:
            raise ValueError("Not enough strict clean pair/event rows for proof selection.")

        schema_audit = FeatureSchemaAuditor(
            mixed_or_derived_denylist=MIXED_OR_DERIVED_INPUT_DENYLIST,
            outcome_leakage_tokens=OUTCOME_LEAKAGE_DENYLIST,
        ).audit_feature_names(dataset.feature_names)
        if not schema_audit.passed:
            raise ValueError(f"Feature schema audit failed: {schema_audit.issues}")

        bank = FeatureBank(dataset.feature_names)
        folds = TaskHeldOutSplitManager(folds=config.folds, seed=config.seed).split(rows)
        proposals = ProposalGenerator(config).generate(bank)
        evaluator = ModelEvaluator(rows, folds)
        evaluations = []
        for proposal in proposals:
            feature_names = bank.features_for_groups(proposal.feature_groups)
            if not feature_names:
                continue
            evaluations.append(evaluator.evaluate(proposal, feature_names))
        evaluations.sort(
            key=lambda item: (
                item["metrics"].get("auc") or -1,
                item["metrics"].get("accuracy") or -1,
                -item["feature_count"],
                item["proposal"]["proposal_id"],
            ),
            reverse=True,
        )
        best = evaluations[0] if evaluations else None
        permutation = (
            self._permutation_test(rows, bank, folds, best, config)
            if best is not None
            else {"enabled": False, "reason": "no best model"}
        )
        ab_flip = self._ab_flip_check(rows, bank, best) if best is not None else {}
        split_manifest = {
            "kind": "task-held-out",
            "fold_count": len(folds),
            "folds": [asdict(fold) for fold in folds],
        }
        manifest = {
            "tag": config.tag,
            "config": {
                **asdict(config),
                "repair_results_path": str(config.repair_results_path),
                "pairs_path": str(config.pairs_path),
                "output_dir": str(config.output_dir),
            },
            "data": {
                "input_rows": len(dataset.rows),
                "evaluated_rows": len(rows),
                "tasks": len({row["task"] for row in rows}),
                "features": len(dataset.feature_names),
                "positive_labels": sum(int(row["label_a_better"]) for row in rows),
                "negative_labels": sum(1 - int(row["label_a_better"]) for row in rows),
            },
            "feature_groups": bank.group_summary(),
        }
        result = PredictionExperimentResult(
            manifest=manifest,
            dataset_audit={**dataset.audit, "feature_schema_audit": schema_audit.to_dict()},
            split_manifest=split_manifest,
            proposals=[asdict(proposal) for proposal in proposals],
            evaluations=evaluations,
            best_result=best,
            permutation=permutation,
            ab_flip=ab_flip,
        )
        output_paths = write_experiment_outputs(config.output_dir, config.tag, result)
        return PredictionExperimentResult(
            **{**asdict(result), "output_paths": output_paths}
        )

    @staticmethod
    def _limit_rows(
        rows: list[dict[str, Any]],
        config: PredictionExperimentConfig,
    ) -> list[dict[str, Any]]:
        return list(rows if config.max_rows is None else rows[: config.max_rows])

    @staticmethod
    def _permutation_test(
        rows: list[dict[str, Any]],
        bank: FeatureBank,
        folds: list[Fold],
        best: dict[str, Any],
        config: PredictionExperimentConfig,
    ) -> dict[str, Any]:
        if config.permutations <= 0:
            return {"enabled": False, "reason": "permutations disabled"}
        proposal = ModelProposal(**best["proposal"])
        feature_names = bank.features_for_groups(proposal.feature_groups)
        observed_auc = best["metrics"].get("auc")
        observed_accuracy = best["metrics"].get("accuracy")
        rng = random.Random(config.seed)
        labels = [row["label_a_better"] for row in rows]
        aucs: list[float] = []
        accuracies: list[float] = []
        evaluator = ModelEvaluator([], folds)
        for _ in range(config.permutations):
            shuffled = labels[:]
            rng.shuffle(shuffled)
            permuted = [
                {**row, "label_a_better": shuffled[index]}
                for index, row in enumerate(rows)
            ]
            evaluator.rows = permuted
            result = evaluator.evaluate(proposal, feature_names)
            if result["metrics"].get("auc") is not None:
                aucs.append(float(result["metrics"]["auc"]))
            if result["metrics"].get("accuracy") is not None:
                accuracies.append(float(result["metrics"]["accuracy"]))
        return {
            "enabled": True,
            "permutations": config.permutations,
            "observed_auc": observed_auc,
            "observed_accuracy": observed_accuracy,
            "mean_auc": statistics.mean(aucs) if aucs else None,
            "max_auc": max(aucs) if aucs else None,
            "mean_accuracy": statistics.mean(accuracies) if accuracies else None,
            "max_accuracy": max(accuracies) if accuracies else None,
            "p_value_auc_ge_observed": _p_value_ge(aucs, observed_auc),
            "p_value_accuracy_ge_observed": _p_value_ge(accuracies, observed_accuracy),
        }

    @staticmethod
    def _ab_flip_check(
        rows: list[dict[str, Any]],
        bank: FeatureBank,
        best: dict[str, Any],
    ) -> dict[str, Any]:
        proposal = ModelProposal(**best["proposal"])
        feature_names = bank.features_for_groups(proposal.feature_groups)
        model = RegularizedLogisticRanker(proposal, feature_names)
        model.fit(rows)
        checked = 0
        max_abs_sum = 0.0
        failures = 0
        for row in rows[: min(50, len(rows))]:
            flipped = {
                key: (
                    -value
                    if key.startswith("delta_") and isinstance(value, int | float)
                    else value
                )
                for key, value in row.items()
            }
            score = model.score(row)
            flipped_score = model.score(flipped)
            max_abs_sum = max(max_abs_sum, abs(score + flipped_score))
            checked += 1
            if abs(score + flipped_score) > 1e-8:
                failures += 1
        return {
            "passed": failures == 0,
            "checked_rows": checked,
            "failures": failures,
            "max_abs_score_plus_flipped_score": max_abs_sum,
            "reason": "no-intercept, no-centering logistic over delta_* features",
        }


def write_experiment_outputs(
    output_dir: Path,
    tag: str,
    result: PredictionExperimentResult,
) -> dict[str, str]:
    output_dir.mkdir(parents=True, exist_ok=True)
    prefix = f"prediction_experiment_{tag}"
    paths = {
        "manifest": output_dir / f"{prefix}_manifest.json",
        "splits": output_dir / f"{prefix}_splits.json",
        "proposals": output_dir / f"{prefix}_proposals.json",
        "evaluations": output_dir / f"{prefix}_evaluations.json",
        "model_results_csv": output_dir / f"{prefix}_model_results.csv",
        "feature_importance_csv": output_dir / f"{prefix}_feature_importance.csv",
        "predictions_csv": output_dir / f"{prefix}_predictions.csv",
        "report": output_dir / f"{prefix}_report.md",
    }
    _write_json(paths["manifest"], {
        "manifest": result.manifest,
        "dataset_audit": result.dataset_audit,
        "permutation": result.permutation,
        "ab_flip": result.ab_flip,
        "best_result": _drop_predictions(result.best_result),
    })
    _write_json(paths["splits"], result.split_manifest)
    _write_json(paths["proposals"], {"proposals": result.proposals})
    _write_json(paths["evaluations"], {
        "evaluations": [_drop_predictions(item) for item in result.evaluations],
        "permutation": result.permutation,
        "ab_flip": result.ab_flip,
    })
    _write_csv(paths["model_results_csv"], _model_result_rows(result.evaluations))
    _write_csv(paths["feature_importance_csv"], _feature_importance_rows(result.best_result))
    _write_csv(paths["predictions_csv"], _prediction_rows(result.best_result))
    paths["report"].write_text(_render_experiment_report(result), encoding="utf-8")
    return {key: str(path) for key, path in paths.items()}


def _classification_metrics(predictions: list[dict[str, Any]]) -> dict[str, Any]:
    if not predictions:
        return {"n": 0, "accuracy": None, "auc": None}
    labels = [int(row["label"]) for row in predictions]
    correct = sum(int(row["correct"]) for row in predictions)
    scores = [(float(row["score"]), int(row["label"])) for row in predictions]
    return {
        "n": len(predictions),
        "accuracy": correct / len(predictions),
        "auc": _auc(scores),
        "positive_labels": sum(labels),
        "negative_labels": len(labels) - sum(labels),
    }


def _select_train_features(
    rows: list[dict[str, Any]],
    feature_names: list[str],
    top_k: int | None,
) -> list[str]:
    if top_k is None or top_k >= len(feature_names):
        return feature_names[:]
    ranked = []
    for feature in feature_names:
        direction = _best_univariate_direction(rows, feature)
        outcomes = []
        for row in rows:
            value = _number(row.get(feature))
            if value is None or value == 0:
                continue
            outcomes.append(int(direction * value > 0) == int(row["label_a_better"]))
        if len(outcomes) >= 3:
            ranked.append((sum(outcomes) / len(outcomes), len(outcomes), feature))
    ranked.sort(reverse=True)
    selected = [feature for _, _, feature in ranked[:top_k]]
    return selected or feature_names[: min(top_k, len(feature_names))]


def _best_univariate_direction(rows: list[dict[str, Any]], feature: str) -> int:
    pos = 0
    neg = 0
    for row in rows:
        value = _number(row.get(feature))
        if value is None or value == 0:
            continue
        label = int(row["label_a_better"])
        pos += int(int(value > 0) == label)
        neg += int(int(value < 0) == label)
    return 1 if pos >= neg else -1


def _feature_std(rows: list[dict[str, Any]], feature: str) -> float:
    values = [_feature_number(row.get(feature)) for row in rows]
    if len(values) < 2:
        return 1.0
    std = statistics.pstdev(values)
    return std if std > 1e-9 else 1.0


def _feature_number(value: Any) -> float:
    if isinstance(value, bool):
        return float(value)
    if isinstance(value, int | float):
        if math.isnan(float(value)) or math.isinf(float(value)):
            return 0.0
        return float(value)
    return 0.0


def _number(value: Any) -> float | None:
    if isinstance(value, bool):
        return None
    return float(value) if isinstance(value, int | float) else None


def _soft_threshold(value: float, shrinkage: float) -> float:
    if value > shrinkage:
        return value - shrinkage
    if value < -shrinkage:
        return value + shrinkage
    return 0.0


def _auc(scores: list[tuple[float, int]]) -> float | None:
    positives = [score for score, label in scores if label == 1]
    negatives = [score for score, label in scores if label == 0]
    if not positives or not negatives:
        return None
    wins = 0.0
    total = 0
    for pos in positives:
        for neg in negatives:
            total += 1
            if pos > neg:
                wins += 1
            elif pos == neg:
                wins += 0.5
    return wins / total if total else None


def _p_value_ge(values: list[float], observed: float | None) -> float | None:
    if observed is None or not values:
        return None
    return (sum(1 for value in values if value >= observed) + 1) / (len(values) + 1)


def _drop_predictions(result: dict[str, Any] | None) -> dict[str, Any] | None:
    if result is None:
        return None
    return {key: value for key, value in result.items() if key != "predictions"}


def _model_result_rows(evaluations: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows = []
    for rank, item in enumerate(evaluations, start=1):
        proposal = item["proposal"]
        metrics = item["metrics"]
        rows.append({
            "rank": rank,
            "proposal_id": proposal["proposal_id"],
            "family": proposal["family"],
            "feature_groups": ",".join(proposal["feature_groups"]),
            "top_k": proposal.get("top_k"),
            "l1": proposal.get("l1"),
            "l2": proposal.get("l2"),
            "feature_count": item["feature_count"],
            "n": metrics.get("n"),
            "accuracy": metrics.get("accuracy"),
            "auc": metrics.get("auc"),
        })
    return rows


def _feature_importance_rows(best: dict[str, Any] | None) -> list[dict[str, Any]]:
    if not best:
        return []
    return [
        {"rank": rank, **item}
        for rank, item in enumerate(best.get("top_coefficients", []), start=1)
    ]


def _prediction_rows(best: dict[str, Any] | None) -> list[dict[str, Any]]:
    if not best:
        return []
    return list(best.get("predictions", []))


def _write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def _write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    fieldnames = sorted({key for row in rows for key in row})
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)


def _render_experiment_report(result: PredictionExperimentResult) -> str:
    manifest = result.manifest
    best = result.best_result or {}
    best_metrics = best.get("metrics", {})
    best_proposal = best.get("proposal", {})
    lines = [
        "# Proof Maintainability Prediction\n\n",
        "This report is generated from a frozen RQ2 repairability dataset. ",
        "No proof generation, event generation, or repair agent call is performed ",
        "inside this stage.\n\n",
        "## Data\n\n",
        f"- input rows: {manifest['data']['input_rows']}\n",
        f"- evaluated rows: {manifest['data']['evaluated_rows']}\n",
        f"- tasks: {manifest['data']['tasks']}\n",
        f"- features: {manifest['data']['features']}\n",
        f"- labels: +={manifest['data']['positive_labels']}, "
        f"-={manifest['data']['negative_labels']}\n\n",
        "## Anti-Cheating\n\n",
        f"- feature schema audit passed: "
        f"{result.dataset_audit['feature_schema_audit']['passed']}\n",
        f"- oracle exposed: {result.dataset_audit.get('oracle_exposed')}\n",
        f"- A/B flip passed: {result.ab_flip.get('passed')}\n",
        f"- dropped pair/events: {result.dataset_audit.get('dropped_pair_events')}\n\n",
        "## Best Model\n\n",
        f"- proposal: `{best_proposal.get('proposal_id')}`\n",
        f"- feature groups: {best_proposal.get('feature_groups')}\n",
        f"- top_k: {best_proposal.get('top_k')}\n",
        f"- L1/L2: {best_proposal.get('l1')} / {best_proposal.get('l2')}\n",
        f"- accuracy: {_fmt(best_metrics.get('accuracy'))}\n",
        f"- AUC: {_fmt(best_metrics.get('auc'))}\n\n",
        "## Permutation Test\n\n",
        f"- enabled: {result.permutation.get('enabled')}\n",
        f"- mean AUC: {_fmt(result.permutation.get('mean_auc'))}\n",
        f"- max AUC: {_fmt(result.permutation.get('max_auc'))}\n",
        f"- p(AUC >= observed): "
        f"{_fmt(result.permutation.get('p_value_auc_ge_observed'))}\n\n",
        "## Top Features\n\n",
        "| rank | feature | importance |\n",
        "|---:|---|---:|\n",
    ]
    for rank, item in enumerate(best.get("top_coefficients", [])[:15], start=1):
        lines.append(f"| {rank} | `{item['feature']}` | {item['importance']:.4f} |\n")
    lines.extend([
        "\n## Top Model Candidates\n\n",
        "| rank | proposal | groups | accuracy | AUC |\n",
        "|---:|---|---|---:|---:|\n",
    ])
    for rank, item in enumerate(result.evaluations[:10], start=1):
        proposal = item["proposal"]
        metrics = item["metrics"]
        lines.append(
            f"| {rank} | `{proposal['proposal_id']}` | "
            f"{','.join(proposal['feature_groups'])} | "
            f"{_fmt(metrics.get('accuracy'))} | {_fmt(metrics.get('auc'))} |\n"
        )
    return "".join(lines)


def _fmt(value: Any) -> str:
    return "n/a" if value is None else f"{float(value):.3f}"


def _slug_float(value: float) -> str:
    return str(value).replace(".", "p").replace("-", "m")
