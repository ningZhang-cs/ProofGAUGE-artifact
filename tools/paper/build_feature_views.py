#!/usr/bin/env python3
from __future__ import annotations

import argparse
import csv
import json
import math
import re
from collections import Counter
from collections.abc import Iterable
from datetime import datetime
from pathlib import Path
from typing import Any

import numpy as np

REPO = Path(__file__).resolve().parents[2]
VERUS_DATASET = REPO / "data/frozen/verus/main_run/analysis/primary_comparisons.json"
ROCQ_DATASET = (
    REPO
    / "data/frozen/rocq/analysis_complete240/"
    / "primary_comparisons.json"
)
ROCQ_LABEL_ANALYSIS = (
    REPO
    / "data/frozen/rocq/analysis_complete240/"
    / "pair_labels.json"
)

SIZE_AND_LAYOUT_FEATURES_VERUS = [
    "delta_proof_lines",
    "delta_proof_context_lines",
    "delta_proof_token_count",
    "delta_proof_unique_token_count",
    "delta_comment_lines",
    "delta_exec_lines",
    "delta_max_proof_block_lines",
    "delta_proof_block_count",
    "delta_by_block_count",
]

SCAFFOLD_FEATURES_VERUS = [
    "delta_assert_count_precise",
    "delta_assert_by_count",
    "delta_calc_count",
    "delta_reveal_count",
    "delta_choose_count",
    "delta_lemma_call_count",
    "delta_invariant_count",
    "delta_ghost_var_count",
    "delta_tracked_count",
    "delta_opens_invariants_count",
    "delta_proof_function_call_count",
    "delta_proof_case_split_count",
    "delta_let_binding_in_proof_count",
]

AUTOMATION_FEATURES_VERUS = [
    "delta_forall_count",
    "delta_exists_count",
    "delta_trigger_count",
    "delta_nonlinear_arith_count",
    "delta_extensional_eq_count",
    "delta_subrange_count",
    "delta_anchor_quantifier_count",
    "delta_anchor_sequence_op_count",
    "delta_anchor_arithmetic_op_count",
    "delta_opaque_automation_anchor_count",
]

DEPENDENCY_FEATURES_VERUS = [
    "delta_spec_fn_count",
    "delta_proof_fn_count",
    "delta_requires_count",
    "delta_ensures_count",
    "delta_decreases_count",
    "delta_loop_count",
    "delta_max_loop_depth",
    "delta_has_nested_loops",
    "delta_macro_rules_count",
    "delta_impl_count",
]

EVENT_INTERACTION_FEATURES_VERUS = [
    "delta_affected_symbol_in_proof_count",
    "delta_old_literal_in_proof_count",
    "delta_new_literal_in_proof_count",
    "delta_explicit_anchor_count",
    "delta_relevant_anchor_count",
    "delta_change_token_hit_anchor_count",
    "delta_anchor_change_token_coverage_count",
    "delta_literal_hit_anchor_count",
    "delta_old_to_new_literal_bridge_anchor_count",
    "delta_affected_function_anchor_count",
    "delta_parameterized_anchor_count",
    "delta_reusable_semantic_anchor_count",
    "delta_semantic_bridge_anchor_count",
    "delta_collection_equality_anchor_count",
    "delta_low_level_anchor_count",
    "delta_magic_literal_anchor_count",
]

CONTROL_FEATURES_VERUS = [
    "event_type_boundary-case-support",
    "event_type_contract-evolution",
    "event_type_exec-behavior-evolution",
    "event_type_representation-refactoring",
]

SIZE_AND_LAYOUT_FEATURES_ROCQ = [
    "delta_proof_lines",
    "delta_proof_density",
    "delta_proof_token_count",
    "delta_proof_unique_token_count",
    "delta_comment_lines",
]

SCAFFOLD_FEATURES_ROCQ = [
    "delta_tactic_step_count",
    "delta_assert_count",
    "delta_rewrite_count",
    "delta_destruct_count",
    "delta_induction_count",
    "delta_intro_count",
    "delta_apply_count",
    "delta_eapply_count",
    "delta_exact_count",
    "delta_assumption_count",
    "delta_reflexivity_count",
    "delta_pose_proof_count",
    "delta_specialize_count",
    "delta_split_count",
    "delta_exists_tactic_count",
    "delta_constructor_count",
]

AUTOMATION_FEATURES_ROCQ = [
    "delta_automation_tactic_count",
    "delta_opaque_tactical_count",
    "delta_auto_count",
    "delta_eauto_count",
    "delta_lia_count",
    "delta_nia_count",
    "delta_ring_count",
    "delta_field_count",
    "delta_intuition_count",
    "delta_firstorder_count",
    "delta_congruence_count",
    "delta_try_count",
    "delta_repeat_count",
    "delta_now_count",
    "delta_solve_count",
]

DEPENDENCY_FEATURES_ROCQ = [
    "delta_lemma_reference_count",
    "delta_named_apply_reference_count",
    "delta_named_rewrite_reference_count",
    "delta_pose_proof_reference_count",
    "delta_specialize_reference_count",
]

CONTROL_STRUCTURE_FEATURES_ROCQ = [
    "delta_proof_bullet_count",
    "delta_tactical_chain_count",
    "delta_simpl_count",
    "delta_cbn_count",
    "delta_unfold_count",
    "delta_inversion_count",
    "delta_case_count",
]

EVENT_INTERACTION_FEATURES_ROCQ = [
    "delta_changed_symbol_in_proof_count",
    "delta_event_statement_token_overlap_count",
    "delta_event_statement_token_coverage",
    "delta_event_token_in_proof_count",
    "delta_event_token_in_tactic_line_count",
    "delta_event_token_in_named_reference_count",
]

CONTROL_FEATURES_ROCQ = [
    "event_type_boundary-case-support",
    "event_type_contract-evolution",
    "event_type_exec-behavior-evolution",
    "event_type_representation-refactoring",
]


STOPWORDS = {
    "theorem",
    "lemma",
    "proof",
    "qed",
    "defined",
    "forall",
    "exists",
    "fun",
    "let",
    "match",
    "with",
    "end",
    "intros",
    "intro",
    "apply",
    "rewrite",
    "simpl",
    "auto",
    "eauto",
    "lia",
    "reflexivity",
    "assumption",
    "true",
    "false",
}


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Extract primary Verus and Rocq features from retained comparisons."
    )
    parser.add_argument("--verus-dataset", type=Path, default=VERUS_DATASET)
    parser.add_argument("--rocq-dataset", type=Path, default=ROCQ_DATASET)
    parser.add_argument("--rocq-label-analysis", type=Path, default=ROCQ_LABEL_ANALYSIS)
    parser.add_argument("--output-dir", type=Path, default=None)
    parser.add_argument("--max-rows", type=int, default=0, help="debug only; 0 means all rows")
    args = parser.parse_args()

    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = args.output_dir or REPO / f"runs/proofgauge-v1/feature-views/{stamp}"
    output_dir.mkdir(parents=True, exist_ok=True)

    verus = build_verus_v2(args.verus_dataset)
    rocq = build_rocq_v2(args.rocq_dataset, args.rocq_label_analysis)
    if args.max_rows > 0:
        verus["rows"] = verus["rows"][: args.max_rows]
        rocq["rows"] = rocq["rows"][: args.max_rows]

    write_dataset(output_dir / "features_verus.json", verus)
    write_dataset(output_dir / "features_rocq.json", rocq)

    inventory_rows = feature_inventory(verus) + feature_inventory(rocq)
    write_csv(output_dir / "feature_inventory.csv", inventory_rows)

    summary = {
        "mode": "feature extraction only; no model fitting",
        "verus": dataset_summary(verus),
        "rocq": dataset_summary(rocq),
    }
    (output_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


def build_verus_v2(dataset_path: Path = VERUS_DATASET) -> dict[str, Any]:
    data = read_json(dataset_path)
    rows = []
    for raw in data["rows"]:
        row = base_row(raw, arm="verus")
        for feature in verus_all_features():
            row[feature] = number(raw.get(feature))
        add_event_type_controls(row, raw.get("event_type"))
        rows.append(row)
    views = {
        "size_and_layout": SIZE_AND_LAYOUT_FEATURES_VERUS,
        "structure_only_v2": SCAFFOLD_FEATURES_VERUS
        + AUTOMATION_FEATURES_VERUS
        + DEPENDENCY_FEATURES_VERUS,
        "event_interaction_only_v2": EVENT_INTERACTION_FEATURES_VERUS,
        "full_atomic_v2": verus_main_features(),
        "full_atomic_v2_plus_event_controls": verus_main_features() + CONTROL_FEATURES_VERUS,
    }
    return finalize_dataset("verus", rows, views)


def build_rocq_v2(
    dataset_path: Path = ROCQ_DATASET,
    label_analysis_path: Path = ROCQ_LABEL_ANALYSIS,
) -> dict[str, Any]:
    data = read_json(dataset_path)
    label_analysis = read_json(label_analysis_path)
    trial_index = {
        (str(row["task_id"]), str(row["event_id"]), str(row["variant_id"])): row
        for row in label_analysis["trial_rows"]
    }
    metrics_cache: dict[tuple[str, str], dict[str, float]] = {}
    rows = []
    missing_trials = 0
    missing_files = 0
    for raw in data["rows"]:
        row = base_row(raw, arm="rocq")
        for feature in rocq_existing_selected_features():
            row[feature] = number(raw.get(feature))
        add_event_type_controls(row, raw.get("event_type"))
        a_trial = trial_index.get((str(raw["task"]), str(raw["event_id"]), str(raw["variant_a"])))
        b_trial = trial_index.get((str(raw["task"]), str(raw["event_id"]), str(raw["variant_b"])))
        if a_trial is None or b_trial is None:
            missing_trials += 1
        else:
            a_metrics = rocq_variant_metrics(a_trial, metrics_cache)
            b_metrics = rocq_variant_metrics(b_trial, metrics_cache)
            if not a_metrics or not b_metrics:
                missing_files += 1
            for key in sorted(set(a_metrics) | set(b_metrics)):
                row[f"delta_{key}"] = number(a_metrics.get(key)) - number(b_metrics.get(key))
        rows.append(row)
    views = {
        "size_and_layout": SIZE_AND_LAYOUT_FEATURES_ROCQ,
        "structure_only_v2": (
            SCAFFOLD_FEATURES_ROCQ
            + AUTOMATION_FEATURES_ROCQ
            + DEPENDENCY_FEATURES_ROCQ
            + CONTROL_STRUCTURE_FEATURES_ROCQ
        ),
        "event_interaction_only_v2": EVENT_INTERACTION_FEATURES_ROCQ,
        "full_atomic_v2": rocq_main_features(),
        "full_atomic_v2_plus_event_controls": rocq_main_features() + CONTROL_FEATURES_ROCQ,
    }
    dataset = finalize_dataset("rocq", rows, views)
    dataset["audit"]["missing_trial_rows"] = missing_trials
    dataset["audit"]["missing_variant_or_changed_files"] = missing_files
    return dataset


def rocq_variant_metrics(
    trial: dict[str, Any], cache: dict[tuple[str, str], dict[str, float]]
) -> dict[str, float]:
    variant_path = str(trial.get("variant_path") or "")
    changed_path = str(trial.get("changed_path") or "")
    key = (variant_path, changed_path)
    if key in cache:
        return cache[key]
    variant = resolve_artifact_path(variant_path)
    changed = resolve_artifact_path(changed_path)
    if not variant.is_file():
        cache[key] = {}
        return {}
    variant_text = variant.read_text(encoding="utf-8", errors="ignore")
    changed_text = changed.read_text(encoding="utf-8", errors="ignore") if changed.is_file() else ""
    metrics = count_rocq_v2_metrics(variant_text, changed_text=changed_text)
    cache[key] = metrics
    return metrics


def resolve_artifact_path(value: str) -> Path:
    path = Path(value)
    return path if path.is_absolute() else REPO / path


def count_rocq_v2_metrics(content: str, *, changed_text: str = "") -> dict[str, float]:
    proof_text = extract_rocq_proof_text(content)
    proof_lines = proof_text.splitlines()
    tactic_lines = [line for line in proof_lines if is_tactic_line(line)]
    named_refs = extract_named_references(proof_text)
    event_tokens = event_tokens_from_change(content, changed_text)

    metrics: dict[str, float] = {
        "intro_count": count_words(("intro", "intros"), proof_text),
        "apply_count": count_word("apply", proof_text),
        "eapply_count": count_word("eapply", proof_text),
        "exact_count": count_word("exact", proof_text),
        "assumption_count": count_word("assumption", proof_text),
        "reflexivity_count": count_word("reflexivity", proof_text),
        "simpl_count": count_word("simpl", proof_text),
        "cbn_count": count_word("cbn", proof_text),
        "unfold_count": count_word("unfold", proof_text),
        "inversion_count": count_word("inversion", proof_text),
        "case_count": count_word("case", proof_text),
        "pose_proof_count": count_phrase("pose proof", proof_text),
        "specialize_count": count_word("specialize", proof_text),
        "split_count": count_word("split", proof_text),
        "exists_tactic_count": count_word("exists", proof_text),
        "constructor_count": count_word("constructor", proof_text),
        "auto_count": count_word("auto", proof_text),
        "eauto_count": count_word("eauto", proof_text),
        "lia_count": count_word("lia", proof_text),
        "nia_count": count_word("nia", proof_text),
        "ring_count": count_word("ring", proof_text),
        "field_count": count_word("field", proof_text),
        "intuition_count": count_word("intuition", proof_text),
        "firstorder_count": count_word("firstorder", proof_text),
        "congruence_count": count_word("congruence", proof_text),
        "try_count": count_word("try", proof_text),
        "repeat_count": count_word("repeat", proof_text),
        "now_count": count_word("now", proof_text),
        "solve_count": count_word("solve", proof_text),
        "named_apply_reference_count": len(
            re.findall(r"\b(?:apply|eapply)\s+([A-Za-z_][A-Za-z0-9_']*)", proof_text)
        ),
        "named_rewrite_reference_count": len(
            re.findall(r"\brewrite\s+(?:<-\s*)?([A-Za-z_][A-Za-z0-9_']*)", proof_text)
        ),
        "pose_proof_reference_count": len(
            re.findall(r"\bpose\s+proof\s+([A-Za-z_][A-Za-z0-9_']*)", proof_text)
        ),
        "specialize_reference_count": len(
            re.findall(r"\bspecialize\s+\(?([A-Za-z_][A-Za-z0-9_']*)", proof_text)
        ),
        "event_token_in_proof_count": token_occurrences(proof_text, event_tokens),
        "event_token_in_tactic_line_count": sum(
            1 for line in tactic_lines if token_occurrences(line, event_tokens) > 0
        ),
        "event_token_in_named_reference_count": sum(1 for ref in named_refs if ref in event_tokens),
    }
    return {key: float(value) for key, value in metrics.items()}


def extract_rocq_proof_text(content: str) -> str:
    spans = re.findall(
        r"\bProof\b\.(.*?)(?:\bQed\.|\bDefined\.|\bAdmitted\.)", content, flags=re.DOTALL
    )
    if spans:
        return "\n".join(spans)
    return content


def is_tactic_line(line: str) -> bool:
    stripped = line.strip()
    return bool(stripped) and not stripped.startswith("(*")


def extract_named_references(proof_text: str) -> list[str]:
    refs: list[str] = []
    patterns = [
        r"\b(?:apply|eapply)\s+([A-Za-z_][A-Za-z0-9_']*)",
        r"\brewrite\s+(?:<-\s*)?([A-Za-z_][A-Za-z0-9_']*)",
        r"\bpose\s+proof\s+([A-Za-z_][A-Za-z0-9_']*)",
        r"\bspecialize\s+\(?([A-Za-z_][A-Za-z0-9_']*)",
    ]
    for pattern in patterns:
        refs.extend(re.findall(pattern, proof_text))
    return refs


def event_tokens_from_change(original: str, changed: str) -> set[str]:
    if not changed:
        return set()
    original_counts = Counter(tokens(original))
    changed_counts = Counter(tokens(changed))
    added = {
        token
        for token, count in changed_counts.items()
        if count > original_counts.get(token, 0)
        and token.lower() not in STOPWORDS
        and len(token) >= 3
    }
    if len(added) > 80:
        most_common = sorted(
            added,
            key=lambda token: changed_counts[token] - original_counts.get(token, 0),
            reverse=True,
        )
        return set(most_common[:80])
    return added


def tokens(text: str) -> list[str]:
    return re.findall(r"[A-Za-z_][A-Za-z0-9_']*", text)


def token_occurrences(text: str, selected_tokens: set[str]) -> int:
    if not selected_tokens:
        return 0
    counts = Counter(tokens(text))
    return int(sum(counts.get(token, 0) for token in selected_tokens))


def count_word(word: str, text: str) -> int:
    return len(re.findall(rf"\b{re.escape(word)}\b", text))


def count_words(words: Iterable[str], text: str) -> int:
    return sum(count_word(word, text) for word in words)


def count_phrase(phrase: str, text: str) -> int:
    return len(re.findall(r"\b" + r"\s+".join(map(re.escape, phrase.split())) + r"\b", text))


def verus_main_features() -> list[str]:
    return (
        SIZE_AND_LAYOUT_FEATURES_VERUS
        + SCAFFOLD_FEATURES_VERUS
        + AUTOMATION_FEATURES_VERUS
        + DEPENDENCY_FEATURES_VERUS
        + EVENT_INTERACTION_FEATURES_VERUS
    )


def verus_all_features() -> list[str]:
    return sorted(set(verus_main_features() + CONTROL_FEATURES_VERUS))


def rocq_existing_selected_features() -> list[str]:
    return sorted(
        set(
            SIZE_AND_LAYOUT_FEATURES_ROCQ
            + [
                "delta_tactic_step_count",
                "delta_assert_count",
                "delta_rewrite_count",
                "delta_destruct_count",
                "delta_induction_count",
                "delta_automation_tactic_count",
                "delta_opaque_tactical_count",
                "delta_lemma_reference_count",
                "delta_proof_bullet_count",
                "delta_tactical_chain_count",
                "delta_changed_symbol_in_proof_count",
                "delta_event_statement_token_overlap_count",
                "delta_event_statement_token_coverage",
            ]
            + CONTROL_FEATURES_ROCQ
        )
    )


def rocq_main_features() -> list[str]:
    return (
        SIZE_AND_LAYOUT_FEATURES_ROCQ
        + SCAFFOLD_FEATURES_ROCQ
        + AUTOMATION_FEATURES_ROCQ
        + DEPENDENCY_FEATURES_ROCQ
        + CONTROL_STRUCTURE_FEATURES_ROCQ
        + EVENT_INTERACTION_FEATURES_ROCQ
    )


def base_row(raw: dict[str, Any], *, arm: str) -> dict[str, Any]:
    return {
        "arm": arm,
        "task": str(raw.get("task", "")),
        "event_id": str(raw.get("event_id", "")),
        "event_type": str(raw.get("event_type", "")),
        "pair_id": str(raw.get("pair_id", "")),
        "label_score_a": number(raw.get("label_score_a")),
        "label_score_b": number(raw.get("label_score_b")),
        "label_score_gap": number(raw.get("label_score_gap")),
        "relative_label_gap": number(raw.get("relative_label_gap")),
        "label_a_better": int(number(raw.get("label_score_a")) < number(raw.get("label_score_b"))),
    }


def add_event_type_controls(row: dict[str, Any], event_type: Any) -> None:
    for item in [
        "boundary-case-support",
        "contract-evolution",
        "exec-behavior-evolution",
        "representation-refactoring",
    ]:
        row[f"event_type_{item}"] = 1.0 if str(event_type) == item else 0.0


def finalize_dataset(
    arm: str, rows: list[dict[str, Any]], views: dict[str, list[str]]
) -> dict[str, Any]:
    clean_views = {
        view: remove_missing_and_constant_features(rows, features)
        for view, features in views.items()
    }
    feature_names = sorted({feature for features in clean_views.values() for feature in features})
    return {
        "arm": arm,
        "rows": rows,
        "feature_names": feature_names,
        "feature_views": clean_views,
        "audit": {
            "rows": len(rows),
            "features_before_view_cleaning": {key: len(value) for key, value in views.items()},
            "features_after_view_cleaning": {key: len(value) for key, value in clean_views.items()},
            "constant_or_missing_removed": {
                key: sorted(set(value) - set(clean_views[key])) for key, value in views.items()
            },
        },
    }


def remove_missing_and_constant_features(
    rows: list[dict[str, Any]], features: list[str]
) -> list[str]:
    output = []
    for feature in dict.fromkeys(features):
        values = [number(row.get(feature)) for row in rows]
        if not values:
            continue
        if all(value == values[0] for value in values):
            continue
        output.append(feature)
    return output


def combine_datasets(verus: dict[str, Any], rocq: dict[str, Any]) -> dict[str, Any]:
    rows = []
    for source in [verus, rocq]:
        for row in source["rows"]:
            copied = dict(row)
            copied["arm_is_verus"] = 1.0 if row["arm"] == "verus" else 0.0
            copied["arm_is_rocq"] = 1.0 if row["arm"] == "rocq" else 0.0
            rows.append(copied)
    views = {}
    for view in [
        "size_and_layout",
        "structure_only_v2",
        "event_interaction_only_v2",
        "full_atomic_v2",
        "full_atomic_v2_plus_event_controls",
    ]:
        features = sorted(
            set(
                verus["feature_views"].get(view, [])
                + rocq["feature_views"].get(view, [])
                + ["arm_is_verus", "arm_is_rocq"]
            )
        )
        views[view] = features
    return finalize_dataset("all", rows, views)


def feature_inventory(dataset: dict[str, Any]) -> list[dict[str, Any]]:
    rows = dataset["rows"]
    output = []
    for view, features in dataset["feature_views"].items():
        for feature in features:
            values = [number(row.get(feature)) for row in rows]
            nonzero = sum(1 for value in values if value != 0.0)
            output.append(
                {
                    "arm": dataset["arm"],
                    "view": view,
                    "feature": feature,
                    "nonzero_rate": safe_div(nonzero, len(values)),
                    "unique_values": len(set(values)),
                    "min": min(values) if values else math.nan,
                    "max": max(values) if values else math.nan,
                }
            )
    return output


def dataset_summary(dataset: dict[str, Any]) -> dict[str, Any]:
    return {
        "rows": len(dataset["rows"]),
        "tasks": len({row["task"] for row in dataset["rows"]}),
        "feature_views": {key: len(value) for key, value in dataset["feature_views"].items()},
        "audit": dataset.get("audit", {}),
    }


def matrix(rows: list[dict[str, Any]], features: list[str]) -> np.ndarray:
    return np.asarray(
        [[number(row.get(feature)) for feature in features] for row in rows], dtype=float
    )


def signed_log_gap(row: dict[str, Any]) -> float:
    return math.log1p(cost_b(row)) - math.log1p(cost_a(row))


def cost_a(row: dict[str, Any]) -> float:
    return number(row.get("label_score_a"))


def cost_b(row: dict[str, Any]) -> float:
    return number(row.get("label_score_b"))


def number(value: Any) -> float:
    if isinstance(value, bool):
        return float(int(value))
    if isinstance(value, (int, float)):
        return float(value) if math.isfinite(float(value)) else 0.0
    try:
        return float(value)
    except Exception:
        return 0.0


def mean(values: Iterable[float]) -> float:
    values = [float(value) for value in values]
    return sum(values) / len(values) if values else math.nan


def safe_div(num: float, den: float) -> float:
    return float(num / den) if den else math.nan


def spearman(a: list[float], b: list[float]) -> float:
    if len(a) != len(b) or len(a) < 2:
        return math.nan
    ra = ranks(a)
    rb = ranks(b)
    ma = mean(ra)
    mb = mean(rb)
    cov = sum((x - ma) * (y - mb) for x, y in zip(ra, rb))
    va = sum((x - ma) ** 2 for x in ra)
    vb = sum((y - mb) ** 2 for y in rb)
    return cov / math.sqrt(va * vb) if va and vb else math.nan


def ranks(values: list[float]) -> list[float]:
    order = sorted(enumerate(values), key=lambda item: item[1])
    out = [0.0] * len(values)
    i = 0
    while i < len(order):
        j = i + 1
        while j < len(order) and order[j][1] == order[i][1]:
            j += 1
        rank = (i + j - 1) / 2.0 + 1.0
        for k in range(i, j):
            out[order[k][0]] = rank
        i = j
    return out


def read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def write_dataset(path: Path, dataset: dict[str, Any]) -> None:
    path.write_text(json.dumps(dataset, indent=2), encoding="utf-8")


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
