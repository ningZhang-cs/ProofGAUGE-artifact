#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import json
import math
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from sklearn.metrics import roc_auc_score


REPO = Path(__file__).resolve().parents[2]
DEFAULT_PREDICTIONS = (
    REPO
    / "data/frozen/paper-results/model-comparison"
    / "endpoint_model_predictions.csv"
)

POLICY_LABELS = {
    "random_expected": "Random",
    "choose_fewer_proof_tokens": "Token-greedy",
    "prob_extra_trees": "ExtraTrees cls.",
    "prob_random_forest": "RF cls.",
}

TABLE_POLICIES = {
    "verus": ["random_expected", "choose_fewer_proof_tokens", "prob_extra_trees", "prob_random_forest"],
    "rocq": ["random_expected", "choose_fewer_proof_tokens", "prob_extra_trees", "prob_random_forest"],
}

PAIRWISE_TESTS = {
    "verus": [
        ("choose_fewer_proof_tokens", "random_expected", "token_greedy_vs_random"),
        ("prob_random_forest", "random_expected", "best_auc_learned_vs_random"),
        ("prob_extra_trees", "random_expected", "best_cost_learned_vs_random"),
        ("prob_random_forest", "choose_fewer_proof_tokens", "rf_learned_vs_token_greedy"),
        ("prob_extra_trees", "choose_fewer_proof_tokens", "et_learned_vs_token_greedy"),
    ],
    "rocq": [
        ("choose_fewer_proof_tokens", "random_expected", "token_greedy_vs_random"),
        ("prob_random_forest", "random_expected", "best_auc_learned_vs_random"),
        ("prob_extra_trees", "random_expected", "best_cost_learned_vs_random"),
        ("prob_random_forest", "choose_fewer_proof_tokens", "rf_learned_vs_token_greedy"),
        ("prob_extra_trees", "choose_fewer_proof_tokens", "et_learned_vs_token_greedy"),
    ],
}


@dataclass(frozen=True)
class MetricBlock:
    cost: float
    regret_recovery: float
    accuracy: float
    auc: float
    random_cost: float
    oracle_cost: float
    rows: int
    tasks: int


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--predictions", type=Path, default=DEFAULT_PREDICTIONS)
    parser.add_argument("--output-dir", type=Path, default=None)
    parser.add_argument("--bootstrap", type=int, default=5000)
    parser.add_argument("--permutations", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=20260629)
    args = parser.parse_args()

    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = args.output_dir or REPO / f"runs/proofgauge-v1/uncertainty/{stamp}"
    output_dir.mkdir(parents=True, exist_ok=True)

    if not args.predictions.exists():
        raise FileNotFoundError(
            f"Missing predictions CSV: {args.predictions}. "
            "The frozen release keeps compact uncertainty outputs, not the large "
            "per-fold prediction file. Rebuild it with tools/paper/"
            "endpoint_model_comparison.py or pass --predictions explicitly."
        )

    raw = pd.read_csv(args.predictions)
    raw = raw[raw["endpoint"] == "proof_local_edits"].copy()
    rng = np.random.default_rng(args.seed)

    row_level: dict[tuple[str, str], pd.DataFrame] = {}
    policy_rows: list[dict[str, Any]] = []
    fold_rows: list[dict[str, Any]] = []

    for arm, policies in TABLE_POLICIES.items():
        for policy in policies:
            policy_raw = raw[(raw["arm"] == arm) & (raw["model"] == policy)]
            if policy_raw.empty:
                continue
            rows = collapse_to_rows(policy_raw)
            row_level[(arm, policy)] = rows
            metrics = metric_block(rows)
            intervals = bootstrap_intervals(rows, args.bootstrap, rng)
            fold_sd = fold_level_sd(policy_raw)
            fold_rows.append({"arm": arm, "policy": policy, "label": POLICY_LABELS[policy], **fold_sd})
            policy_rows.append(
                {
                    "arm": arm,
                    "policy": policy,
                    "label": POLICY_LABELS[policy],
                    "rows": metrics.rows,
                    "tasks": metrics.tasks,
                    "cost": metrics.cost,
                    "cost_ci_low": intervals["cost"][0],
                    "cost_ci_high": intervals["cost"][1],
                    "regret_recovery": metrics.regret_recovery,
                    "regret_recovery_ci_low": intervals["regret_recovery"][0],
                    "regret_recovery_ci_high": intervals["regret_recovery"][1],
                    "accuracy": metrics.accuracy,
                    "accuracy_ci_low": intervals["accuracy"][0],
                    "accuracy_ci_high": intervals["accuracy"][1],
                    "auc": metrics.auc,
                    "auc_ci_low": intervals["auc"][0],
                    "auc_ci_high": intervals["auc"][1],
                    "fold_cost_sd": fold_sd["fold_cost_sd"],
                    "fold_auc_sd": fold_sd["fold_auc_sd"],
                    "fold_accuracy_sd": fold_sd["fold_accuracy_sd"],
                }
            )

    test_rows: list[dict[str, Any]] = []
    for arm, tests in PAIRWISE_TESTS.items():
        for left, right, name in tests:
            if (arm, left) not in row_level or (arm, right) not in row_level:
                continue
            test_rows.append(
                {
                    "arm": arm,
                    "comparison": name,
                    "left_policy": left,
                    "left_label": POLICY_LABELS[left],
                    "right_policy": right,
                    "right_label": POLICY_LABELS[right],
                    **paired_cluster_test(
                        row_level[(arm, left)],
                        row_level[(arm, right)],
                        args.permutations,
                        rng,
                    ),
                }
            )

    write_csv(output_dir / "table2_policy_cluster_bootstrap.csv", policy_rows)
    write_csv(output_dir / "table2_pairwise_cluster_tests.csv", test_rows)
    write_csv(output_dir / "table2_fold_level_sd.csv", fold_rows)

    summary = {
        "predictions": str(args.predictions),
        "bootstrap": args.bootstrap,
        "auc_bootstrap": args.bootstrap,
        "permutations": args.permutations,
        "seed": args.seed,
        "notes": [
            "Repeated held-out predictions are averaged per row before task-cluster bootstrap.",
            "Bootstrap resamples theorem tasks with replacement.",
            "Pairwise tests are theorem-task clustered sign-flip tests on row-level selected cost and correctness differences.",
            "Fold-level SD is computed over the 50 repeated held-out folds.",
        ],
        "policy_metrics": policy_rows,
        "pairwise_tests": test_rows,
        "fold_level_sd": fold_rows,
    }
    (output_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (output_dir / "summary.md").write_text(render_summary(policy_rows, test_rows), encoding="utf-8")
    print(json.dumps({"output_dir": str(output_dir)}, indent=2))


def collapse_to_rows(raw: pd.DataFrame) -> pd.DataFrame:
    out: list[dict[str, Any]] = []
    for _, group in raw.groupby("base_row_index", sort=False):
        first = group.iloc[0]
        selected = float(group["selected_cost"].mean())
        if first["model"] == "random_expected":
            correct = 0.5
        else:
            correct = float((group["selected_cost"] == group["oracle_cost"]).mean())
        out.append(
            {
                "row_index": int(first["base_row_index"]),
                "task": str(first["task"]),
                "cost_a": float(first["cost_a"]),
                "cost_b": float(first["cost_b"]),
                "oracle_cost": float(first["oracle_cost"]),
                "random_cost": float(first["random_cost"]),
                "selected_cost": selected,
                "correct": correct,
                "score": float(group["score"].mean()),
                "label": int(first["label_a_better"]),
            }
        )
    return pd.DataFrame(out)


def metric_block(rows: pd.DataFrame) -> MetricBlock:
    random_cost = float(rows["random_cost"].mean())
    oracle_cost = float(rows["oracle_cost"].mean())
    selected_cost = float(rows["selected_cost"].mean())
    denominator = random_cost - oracle_cost
    regret_recovery = (random_cost - selected_cost) / denominator if denominator else math.nan
    return MetricBlock(
        cost=selected_cost,
        regret_recovery=float(regret_recovery),
        accuracy=float(rows["correct"].mean()),
        auc=auc(rows["label"].to_numpy(), rows["score"].to_numpy()),
        random_cost=random_cost,
        oracle_cost=oracle_cost,
        rows=int(len(rows)),
        tasks=int(rows["task"].nunique()),
    )


def bootstrap_intervals(rows: pd.DataFrame, iterations: int, rng: np.random.Generator) -> dict[str, tuple[float, float]]:
    tasks = np.array(sorted(rows["task"].unique()))
    clusters = [np.where(rows["task"].to_numpy() == task)[0] for task in tasks]
    values = {key: [] for key in ("cost", "regret_recovery", "accuracy", "auc")}
    for _ in range(iterations):
        picks = rng.integers(0, len(tasks), len(tasks))
        sample_index = np.concatenate([clusters[index] for index in picks])
        sample = rows.iloc[sample_index]
        metrics = metric_block(sample)
        values["cost"].append(metrics.cost)
        values["regret_recovery"].append(metrics.regret_recovery)
        values["accuracy"].append(metrics.accuracy)
        values["auc"].append(metrics.auc)
    return {
        key: (
            float(np.nanpercentile(value, 2.5)),
            float(np.nanpercentile(value, 97.5)),
        )
        for key, value in values.items()
    }


def paired_cluster_test(
    left: pd.DataFrame,
    right: pd.DataFrame,
    permutations: int,
    rng: np.random.Generator,
) -> dict[str, float]:
    left_indexed = left.set_index("row_index")
    right_indexed = right.set_index("row_index")
    common = left_indexed.index.intersection(right_indexed.index)
    left_common = left_indexed.loc[common]
    right_common = right_indexed.loc[common]
    task = left_common["task"].to_numpy()
    cost_diff = left_common["selected_cost"].to_numpy() - right_common["selected_cost"].to_numpy()
    accuracy_diff = left_common["correct"].to_numpy() - right_common["correct"].to_numpy()

    tasks = np.array(sorted(set(task)))
    clusters = [np.where(task == item)[0] for item in tasks]
    observed_cost = float(cost_diff.mean())
    observed_accuracy = float(accuracy_diff.mean())
    cost_extreme = 0
    accuracy_extreme = 0
    n = len(cost_diff)
    for _ in range(permutations):
        cost_sum = 0.0
        accuracy_sum = 0.0
        for cluster in clusters:
            sign = 1.0 if rng.random() < 0.5 else -1.0
            cost_sum += sign * float(cost_diff[cluster].sum())
            accuracy_sum += sign * float(accuracy_diff[cluster].sum())
        if abs(cost_sum / n) >= abs(observed_cost) - 1e-12:
            cost_extreme += 1
        if abs(accuracy_sum / n) >= abs(observed_accuracy) - 1e-12:
            accuracy_extreme += 1
    return {
        "rows": int(n),
        "tasks": int(len(tasks)),
        "delta_cost": observed_cost,
        "delta_accuracy": observed_accuracy,
        "p_cost_two_sided": float((cost_extreme + 1) / (permutations + 1)),
        "p_accuracy_two_sided": float((accuracy_extreme + 1) / (permutations + 1)),
    }


def fold_level_sd(raw: pd.DataFrame) -> dict[str, float]:
    blocks = []
    for _, group in raw.groupby(["repeat", "fold"], sort=False):
        blocks.append(metric_block(collapse_to_rows(group)))
    return {
        "folds": len(blocks),
        "fold_cost_mean": float(np.mean([block.cost for block in blocks])),
        "fold_cost_sd": float(np.std([block.cost for block in blocks], ddof=1)),
        "fold_accuracy_mean": float(np.mean([block.accuracy for block in blocks])),
        "fold_accuracy_sd": float(np.std([block.accuracy for block in blocks], ddof=1)),
        "fold_auc_mean": float(np.nanmean([block.auc for block in blocks])),
        "fold_auc_sd": float(np.nanstd([block.auc for block in blocks], ddof=1)),
    }


def auc(labels: np.ndarray, scores: np.ndarray) -> float:
    if len(set(labels.tolist())) < 2:
        return math.nan
    return float(roc_auc_score(labels, scores))


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    keys = sorted({key for row in rows for key in row})
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=keys)
        writer.writeheader()
        writer.writerows(rows)


def render_summary(policy_rows: list[dict[str, Any]], test_rows: list[dict[str, Any]]) -> str:
    lines = ["# Table II uncertainty", ""]
    lines.append("| arm | policy | rows | cost [95% CI] | reg. [95% CI] | acc. [95% CI] | AUC [95% CI] | fold cost SD | fold AUC SD |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for row in policy_rows:
        lines.append(
            "| {arm} | {label} | {rows} | {cost:.2f} [{cost_ci_low:.2f},{cost_ci_high:.2f}] | "
            "{regret_recovery:.2f} [{regret_recovery_ci_low:.2f},{regret_recovery_ci_high:.2f}] | "
            "{accuracy:.2f} [{accuracy_ci_low:.2f},{accuracy_ci_high:.2f}] | "
            "{auc:.2f} [{auc_ci_low:.2f},{auc_ci_high:.2f}] | {fold_cost_sd:.2f} | {fold_auc_sd:.2f} |".format(**row)
        )
    lines.extend(["", "| arm | comparison | delta cost | p cost | delta acc. | p acc. |", "|---|---:|---:|---:|---:|---:|"])
    for row in test_rows:
        lines.append(
            "| {arm} | {left_label} vs {right_label} | {delta_cost:.2f} | {p_cost_two_sided:.4f} | "
            "{delta_accuracy:.2f} | {p_accuracy_two_sided:.4f} |".format(**row)
        )
    lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    main()
