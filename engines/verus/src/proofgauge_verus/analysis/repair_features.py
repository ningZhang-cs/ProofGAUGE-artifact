from __future__ import annotations

import difflib
import hashlib
import json
import math
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofgauge_verus.analysis.anchor_quality import (
    compute_anchor_quality_metrics,
    event_context_from,
    extract_anchors,
)
from proofgauge_verus.analysis.experiment_audit import FeatureSchemaAuditor
from proofgauge_verus.analysis.maintainability_metrics import count_maintainability_metrics

PROOF_ATOMIC_FEATURES = [
    "total_lines",
    "nonempty_lines",
    "comment_lines",
    "exec_lines",
    "proof_lines",
    "max_proof_block_lines",
    "proof_block_count",
    "by_block_count",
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
    "assert_count_precise",
    "assert_by_count",
    "assume_count",
    "admit_count",
    "lemma_call_count",
    "reveal_count",
    "broadcast_use_count",
    "calc_count",
    "choose_count",
    "ghost_var_count",
    "tracked_count",
    "opens_invariants_count",
    "forall_count",
    "exists_count",
    "trigger_count",
    "subrange_count",
    "take_count",
    "skip_count",
    "extensional_eq_count",
    "nonlinear_arith_count",
    "rlimit_attr_count",
    "external_body_count",
    "macro_rules_count",
    "trait_decl_count",
    "impl_count",
]

PRE_VERIFIER_FEATURES = [
    "pre_verification_time_ms",
    "pre_smt_time_ms",
    "pre_rlimit_count",
]

EVENT_ATOMIC_FEATURES = [
    "event_added_lines",
    "event_removed_lines",
    "event_hunk_count",
    "event_affected_item_count",
    "event_old_literal_count",
    "event_new_literal_count",
    "event_added_requires_count",
    "event_added_ensures_count",
    "event_added_invariant_count",
    "event_added_assert_count",
    "event_added_exec_line_count",
    "event_added_spec_line_count",
    "event_added_proof_line_count",
]

ANCHOR_KINDS = [
    "assert",
    "assert_by",
    "invariant",
    "calc",
    "reveal",
    "choose",
    "lemma_call",
    "proof_contract",
]

PROOF_ADAPTATION_LABELS = {
    "proof_adaptation_lines",
    "proof_adaptation_patch_lines",
}

MIXED_OR_DERIVED_INPUT_DENYLIST = {
    "proof_atom_count",
    "proof_burden_score",
    "smt_fragility_score",
    "locality_proxy_score",
    "dependency_proxy_score",
    "proof_exec_ratio",
    "proof_density",
    "avg_proof_block_lines",
    "unsound_escape_count",
    "anchor_support_score",
    "quality_adjusted_anchor_score",
    "quality_per_relevant_anchor",
    "abstraction_alignment_score",
    "repair_by_substitution_score",
    "parameterized_anchor_share",
    "semantic_anchor_share",
    "low_level_expansion_penalty",
    "low_level_anchor_share",
    "magic_constant_churn_score",
    "opaque_automation_penalty",
    "anchor_precision",
    "anchor_coverage",
}

OUTCOME_LEAKAGE_DENYLIST = (
    "repair_effort",
    "total_turns",
    "total_tokens",
    "total_time",
    "verified_after_change",
    "consistent",
    "patch_added",
    "patch_deleted",
    "proof_diff",
    "final_",
    "agent_",
    "cost_usd",
    "stream",
)


@dataclass(frozen=True)
class RepairDataset:
    rows: list[dict[str, Any]]
    feature_names: list[str]
    audit: dict[str, Any]


def build_repair_dataset(
    repair_results_path: Path,
    pairs_path: Path,
    *,
    label_strategy: str = "proof_adaptation_lines",
) -> RepairDataset:
    repair_payload = _read_json(repair_results_path)
    pair_payload = _read_json(pairs_path)
    repairs = repair_payload.get("results", [])
    archived = not any(item.get("trial_dir") for item in repairs) and any(
        item.get("input_path") and item.get("final_path") for item in repairs
    )
    if archived:
        repairs = _resolve_archived_repairs(repairs, repair_results_path)
    pairs = pair_payload.get("pairs", [])
    pair_by_id = {str(pair["pair_id"]): pair for pair in pairs}
    oracle_exposed = bool((repair_payload.get("summary") or {}).get("expose_oracle"))

    trial_rows = []
    skipped_trials = Counter()
    duplicate_inputs: dict[tuple[str, str], list[str]] = defaultdict(list)
    duplicate_normalized_inputs: dict[tuple[str, str], list[str]] = defaultdict(list)
    for item in repairs:
        if not item.get("trial_dir"):
            skipped_trials["not_archived" if archived else "missing_trial_dir"] += 1
            continue
        trial = _trial_features(item, pair_by_id)
        if trial is None:
            skipped_trials["missing_input_variant"] += 1
            continue
        duplicate_inputs[(str(trial["task"]), str(trial["input_sha256"]))].append(
            str(trial["trial_id"])
        )
        duplicate_normalized_inputs[
            (str(trial["task"]), str(trial["normalized_input_sha256"]))
        ].append(str(trial["trial_id"]))
        trial_rows.append(trial)

    pair_rows = []
    grouped: dict[tuple[str, str], dict[str, dict[str, Any]]] = defaultdict(dict)
    for row in trial_rows:
        grouped[(str(row["pair_id"]), str(row["event_id"]))][str(row["variant"])] = row

    dropped_pair_events = Counter()
    for (pair_id, event_id), sides in grouped.items():
        if "A" not in sides or "B" not in sides:
            dropped_pair_events["missing_side"] += 1
            continue
        a = sides["A"]
        b = sides["B"]
        if a["input_sha256"] == b["input_sha256"]:
            dropped_pair_events["identical_input_pair"] += 1
            continue
        if a["normalized_input_sha256"] == b["normalized_input_sha256"]:
            dropped_pair_events["normalized_identical_input_pair"] += 1
            continue
        if not (
            a["verified_after_change"]
            and b["verified_after_change"]
            and a["consistent"]
            and b["consistent"]
        ):
            dropped_pair_events["not_strict_clean"] += 1
            continue
        a_label_score = _label_score(a, label_strategy)
        b_label_score = _label_score(b, label_strategy)
        if (
            a_label_score is None
            or b_label_score is None
            or a_label_score == b_label_score
        ):
            dropped_pair_events[f"missing_or_tied_{label_strategy}"] += 1
            continue
        pair_rows.append(
            _pairwise_row(
                pair_id,
                event_id,
                a,
                b,
                a_label_score,
                b_label_score,
                label_strategy=label_strategy,
            )
        )

    feature_names = sorted({
        key
        for row in pair_rows
        for key in row
        if key.startswith("delta_") and _is_model_feature_name(key)
    })
    leakage_columns = [
        name
        for name in feature_names
        if _is_forbidden_model_feature_name(name)
    ]
    schema_audit = FeatureSchemaAuditor(
        mixed_or_derived_denylist=MIXED_OR_DERIVED_INPUT_DENYLIST,
        outcome_leakage_tokens=OUTCOME_LEAKAGE_DENYLIST,
    ).audit_feature_names(feature_names)

    duplicate_groups = [
        {"task": task, "sha256": sha, "trial_ids": ids}
        for (task, sha), ids in duplicate_inputs.items()
        if len(ids) > 1
    ]
    normalized_duplicate_groups = [
        {"task": task, "normalized_sha256": sha, "trial_ids": ids}
        for (task, sha), ids in duplicate_normalized_inputs.items()
        if len(ids) > 1
    ]

    audit = {
        "input_source": "repair_artifacts" if archived else "trial_directories",
        "repair_attempts": len(repairs),
        "trial_rows": len(trial_rows),
        "pair_event_groups": len(grouped),
        "strict_pair_rows": len(pair_rows),
        "strict_tasks": len({row["task"] for row in pair_rows}),
        "skipped_trials": dict(skipped_trials),
        "dropped_pair_events": dict(dropped_pair_events),
        "feature_count": len(feature_names),
        "leakage_columns": leakage_columns,
        "feature_schema_audit": schema_audit.to_dict(),
        "oracle_exposed": oracle_exposed,
        "oracle_exposure_violation": oracle_exposed,
        "label_strategy": label_strategy,
        "duplicate_input_groups": len(duplicate_groups),
        "duplicate_input_trials": sum(len(group["trial_ids"]) for group in duplicate_groups),
        "duplicate_examples": duplicate_groups[:8],
        "duplicate_normalized_input_groups": len(normalized_duplicate_groups),
        "duplicate_normalized_input_trials": sum(
            len(group["trial_ids"]) for group in normalized_duplicate_groups
        ),
        "duplicate_normalized_examples": normalized_duplicate_groups[:8],
        "ab_flip_safe": all(name.startswith("delta_") for name in feature_names),
        "denied_mixed_features_present": sorted(
            name for name in feature_names if _strip_delta(name) in MIXED_OR_DERIVED_INPUT_DENYLIST
        ),
    }
    return RepairDataset(pair_rows, feature_names, audit)


def _resolve_archived_repairs(repairs: list[dict], repair_results_path: Path) -> list[dict]:
    root = repair_results_path.resolve().parent.parent

    def local(value: str) -> Path:
        raw = Path(value)
        if raw.is_absolute():
            candidate = raw.resolve()
            if candidate.is_relative_to(root):
                return candidate
            raise ValueError(f"Invalid archived repair path: {value}")
        for base in (root, *root.parents):
            candidate = (base / raw).resolve()
            if candidate.exists() and candidate.is_relative_to(root):
                return candidate
        parts = raw.parts
        if root.name in parts:
            idx = len(parts) - 1 - parts[::-1].index(root.name)
            candidate = (root / Path(*parts[idx + 1:])).resolve()
            if candidate.is_relative_to(root):
                return candidate
        raise ValueError(f"Invalid archived repair path: {value}")

    seen: set[tuple[str, str, str, str, str]] = set()
    resolved = []

    def identity(item: dict[str, Any]) -> tuple[str, str, str, str, str]:
        return tuple(str(item[k]) for k in ("task", "pair_id", "event_id", "variant", "trial_id"))

    for item in repairs:
        input_value = item.get("input_path")
        final_value = item.get("final_path")
        if not input_value or not final_value:
            resolved.append(item)
            continue
        key = identity(item)
        if key in seen:
            raise ValueError(f"Duplicate archived repair: {key}")
        seen.add(key)
        original, final = local(str(input_value)), local(str(final_value))
        if original.name != "input_variant.rs" or final != original.with_name("final.rs"):
            raise ValueError(f"Inconsistent archived trial directory: {key}")
        if not original.is_file() or not final.is_file():
            raise ValueError(f"Missing archived repair files: {key}")
        result = item["result"]
        consistent = (result.get("consistency_audit") or {}).get("passed")
        accepted = result.get("verified") is True and consistent is True
        if "verified_after_change" in result:
            accepted = accepted and result["verified_after_change"] is True
        events = local(str(item["event_dir"]))
        if not (events / "event.json").is_file():
            raise ValueError(f"Missing public event inputs: {key}")
        resolved.append(dict(item, trial_dir=str(original.parent), event_dir=str(events),
                             result=dict(result, verified_after_change=accepted)))
    return resolved


def _trial_features(
    item: dict[str, Any],
    pair_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any] | None:
    trial_dir = Path(str(item.get("trial_dir") or ""))
    input_path = trial_dir / "input_variant.rs"
    if not input_path.is_file():
        return None

    content = input_path.read_text(encoding="utf-8")
    event_json = _load_event_json(item, trial_dir)
    event_patch = _load_event_patch(item, trial_dir)
    side = str(item.get("variant") or "").upper()
    pair = pair_by_id.get(str(item.get("pair_id") or ""), {})
    pair_metrics = pair.get(f"variant_{side.lower()}_metrics", {})
    if not isinstance(pair_metrics, dict):
        pair_metrics = {}
    features = extract_atomic_features(
        content,
        event_json=event_json,
        event_patch=event_patch,
        pre_verifier=pair_metrics,
    )

    result = item.get("result", {})
    if not isinstance(result, dict):
        result = {}
    audit = result.get("consistency_audit") or {}
    changed_variant_path = trial_dir / "changed_variant.rs"
    diff_base_content = (
        changed_variant_path.read_text(encoding="utf-8")
        if changed_variant_path.is_file()
        else content
    )
    final_path = trial_dir / "final.rs"
    final_content = (
        final_path.read_text(encoding="utf-8") if final_path.is_file() else ""
    )
    repair_burden = (
        _repair_diff_burden(diff_base_content, final_content) if final_content else {}
    )
    return {
        "trial_id": item.get("trial_id"),
        "task": item.get("task"),
        "pair_id": item.get("pair_id"),
        "event_id": item.get("event_id"),
        "variant": side,
        "input_sha256": hashlib.sha256(content.encode("utf-8")).hexdigest(),
        "normalized_input_sha256": _normalized_proof_hash(content),
        "repair_effort_score": result.get("repair_effort_score"),
        "patch_added_lines": result.get("patch_added_lines"),
        "patch_deleted_lines": result.get("patch_deleted_lines"),
        "proof_diff_lines": result.get("proof_diff_lines"),
        "repair_raw_changed_lines": repair_burden.get("raw_changed_lines"),
        "repair_nontrivial_changed_lines": repair_burden.get("nontrivial_changed_lines"),
        "repair_contract_surface_changed_lines": repair_burden.get(
            "contract_surface_changed_lines"
        ),
        "repair_exec_body_changed_lines": repair_burden.get("exec_body_changed_lines"),
        "repair_proof_adaptation_changed_lines": repair_burden.get(
            "proof_adaptation_changed_lines"
        ),
        "repair_scaffold_changed_lines": repair_burden.get("scaffold_changed_lines"),
        "repair_proof_context_changed_lines": repair_burden.get(
            "proof_context_changed_lines"
        ),
        "repair_unclassified_changed_lines": repair_burden.get(
            "unclassified_changed_lines"
        ),
        "verified_after_change": bool(result.get("verified_after_change")),
        "consistent": bool(audit.get("passed")),
        "pre_repair_success": result.get("pre_repair_success"),
        "features": features,
        "event_type": event_json.get("change_type", "unknown"),
    }


def extract_atomic_features(
    content: str,
    *,
    event_json: dict[str, Any] | None = None,
    event_patch: str = "",
    pre_verifier: dict[str, Any] | None = None,
) -> dict[str, float]:
    static = count_maintainability_metrics(content)
    features: dict[str, float] = {}
    for name in PROOF_ATOMIC_FEATURES:
        features[name] = _feature_number(static.get(name))
    features["todo_count"] = _count(r"\btodo!\s*\(", content)
    features["unimplemented_count"] = _count(r"\bunimplemented!\s*\(", content)
    features["assert_false_count"] = _count(r"\bassert\s*\(\s*false\s*\)", content)
    proof_text = extract_verus_proof_text(content)
    proof_code_tokens = re.findall(
        r"[A-Za-z_][A-Za-z0-9_']*|::|==>|<=|>=|!=|&&|\|\||[{}()[\].,;:+\-*/=<>&|!]",
        proof_text,
    )
    proof_ident_tokens = {
        tok for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", proof_text) if len(tok) > 1
    }
    features["proof_token_count"] = float(len(proof_code_tokens))
    features["proof_unique_token_count"] = float(len(proof_ident_tokens))
    features["proof_context_lines"] = float(len(proof_text.splitlines()))

    pre_verifier = pre_verifier or {}
    features["pre_verification_time_ms"] = _feature_number(
        pre_verifier.get("verification_time_ms")
    )
    features["pre_smt_time_ms"] = _feature_number(pre_verifier.get("smt_time_ms"))
    features["pre_rlimit_count"] = _feature_number(pre_verifier.get("rlimit_count"))

    features.update(_event_features(event_json or {}, event_patch))
    features.update(_interaction_features(content, event_json or {}, event_patch))
    return features


def _event_features(event_json: dict[str, Any], event_patch: str) -> dict[str, float]:
    added_lines = [
        line[1:]
        for line in event_patch.splitlines()
        if line.startswith("+") and not line.startswith("+++")
    ]
    removed_lines = [
        line[1:]
        for line in event_patch.splitlines()
        if line.startswith("-") and not line.startswith("---")
    ]
    added = "\n".join(added_lines)
    context = event_context_from(event_json, event_patch)
    return {
        "event_added_lines": float(len(added_lines)),
        "event_removed_lines": float(len(removed_lines)),
        "event_hunk_count": float(_count(r"^@@", event_patch, flags=re.MULTILINE)),
        "event_affected_item_count": float(len(event_json.get("affected_items") or [])),
        "event_old_literal_count": float(len(context.old_literals)),
        "event_new_literal_count": float(len(context.new_literals)),
        "event_added_requires_count": float(_count(r"\brequires\b", added)),
        "event_added_ensures_count": float(_count(r"\bensures\b", added)),
        "event_added_invariant_count": float(_count(r"\binvariant\b", added)),
        "event_added_assert_count": float(_count(r"\bassert\s*[(!({]", added)),
        "event_added_exec_line_count": float(
            sum(1 for line in added_lines if _looks_exec_line(line))
        ),
        "event_added_spec_line_count": float(
            sum(1 for line in added_lines if _looks_spec_line(line))
        ),
        "event_added_proof_line_count": float(
            sum(1 for line in added_lines if _looks_proof_line(line))
        ),
    }


def _interaction_features(
    content: str,
    event_json: dict[str, Any],
    event_patch: str,
) -> dict[str, float]:
    context = event_context_from(event_json, event_patch)
    symbols = context.affected_symbols
    old_literals = context.old_literals
    new_literals = context.new_literals
    anchors = extract_anchors(content)
    quality = compute_anchor_quality_metrics(
        content,
        event_json=event_json,
        event_patch=event_patch,
    )
    anchor_rows = quality.get("anchor_details", [])

    features: dict[str, float] = {
        "affected_symbol_in_proof_count": float(_token_occurrences(content, symbols)),
        "old_literal_in_proof_count": float(_literal_occurrences(content, old_literals)),
        "new_literal_in_proof_count": float(_literal_occurrences(content, new_literals)),
        "explicit_anchor_count": float(len(anchors)),
        "relevant_anchor_count": float(
            sum(1 for row in anchor_rows if row.get("is_relevant"))
        ),
    }
    for kind in ANCHOR_KINDS:
        kind_rows = [row for row in anchor_rows if row.get("kind") == kind]
        features[f"{kind}_anchor_count"] = float(len(kind_rows))
        features[f"relevant_{kind}_anchor_count"] = float(
            sum(1 for row in kind_rows if row.get("is_relevant"))
        )
        kind_text = "\n".join(str(row.get("text") or "") for row in kind_rows)
        features[f"affected_symbol_in_{kind}_count"] = float(
            _token_occurrences(kind_text, symbols)
        )
        features[f"old_literal_in_{kind}_count"] = float(
            _literal_occurrences(kind_text, old_literals)
        )
        features[f"new_literal_in_{kind}_count"] = float(
            _literal_occurrences(kind_text, new_literals)
        )
        features[f"change_token_hit_{kind}_anchor_count"] = float(
            sum(1 for row in kind_rows if row.get("event_token_hits"))
        )

    covered_event_tokens = {
        token
        for row in anchor_rows
        for token in row.get("event_token_hits", [])
    }
    features["anchor_change_token_coverage_count"] = float(len(covered_event_tokens))
    features["change_token_hit_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("event_token_hits"))
    )
    features["change_token_hit_total"] = float(
        sum(len(row.get("event_token_hits", [])) for row in anchor_rows)
    )
    features["literal_hit_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("literal_hits"))
    )
    features["literal_hit_total"] = float(
        sum(len(row.get("literal_hits", [])) for row in anchor_rows)
    )
    features["old_literal_hit_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("old_literal_hits"))
    )
    features["old_literal_hit_total"] = float(
        sum(len(row.get("old_literal_hits", [])) for row in anchor_rows)
    )
    features["new_literal_hit_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("new_literal_hits"))
    )
    features["new_literal_hit_total"] = float(
        sum(len(row.get("new_literal_hits", [])) for row in anchor_rows)
    )
    features["affected_function_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("affected_function_hit"))
    )
    features["relevant_anchor_in_affected_function_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("affected_function_hit") and row.get("is_relevant")
        )
    )
    features["parameterized_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("parameterized"))
    )
    features["relevant_parameterized_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("parameterized") and row.get("is_relevant")
        )
    )
    features["reusable_semantic_anchor_count"] = float(
        sum(1 for row in anchor_rows if row.get("reusable_semantic_anchor"))
    )
    features["relevant_reusable_semantic_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("reusable_semantic_anchor") and row.get("is_relevant")
        )
    )
    features["parameterized_lemma_call_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "lemma_call" and row.get("parameterized")
        )
    )
    features["parameterized_relevant_lemma_call_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "lemma_call"
            and row.get("parameterized")
            and row.get("is_relevant")
        )
    )
    features["qualified_lemma_call_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "lemma_call" and "::" in str(row.get("text") or "")
        )
    )
    features["relevant_qualified_lemma_call_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "lemma_call"
            and "::" in str(row.get("text") or "")
            and row.get("is_relevant")
        )
    )
    features["lemma_call_argument_total"] = float(
        sum(
            float(row.get("argument_count") or 0)
            for row in anchor_rows
            if row.get("kind") == "lemma_call"
        )
    )
    features["relevant_lemma_call_argument_total"] = float(
        sum(
            float(row.get("argument_count") or 0)
            for row in anchor_rows
            if row.get("kind") == "lemma_call" and row.get("is_relevant")
        )
    )
    features["parameterized_proof_contract_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "proof_contract" and row.get("parameterized")
        )
    )
    features["parameterized_relevant_proof_contract_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "proof_contract"
            and row.get("parameterized")
            and row.get("is_relevant")
        )
    )
    features["proof_contract_argument_total"] = float(
        sum(
            float(row.get("argument_count") or 0)
            for row in anchor_rows
            if row.get("kind") == "proof_contract"
        )
    )
    features["relevant_proof_contract_argument_total"] = float(
        sum(
            float(row.get("argument_count") or 0)
            for row in anchor_rows
            if row.get("kind") == "proof_contract" and row.get("is_relevant")
        )
    )
    features["magic_literal_anchor_count"] = float(
        sum(1 for row in anchor_rows if float(row.get("magic_constant_penalty") or 0) > 0)
    )
    features["relevant_magic_literal_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if float(row.get("magic_constant_penalty") or 0) > 0
            and row.get("is_relevant")
        )
    )
    features["low_level_anchor_count"] = float(
        sum(1 for row in anchor_rows if float(row.get("low_level_penalty") or 0) > 0)
    )
    features["relevant_low_level_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if float(row.get("low_level_penalty") or 0) > 0 and row.get("is_relevant")
        )
    )
    features["low_level_assert_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") in {"assert", "assert_by"}
            and float(row.get("low_level_penalty") or 0) > 0
        )
    )
    features["opaque_automation_anchor_count"] = float(
        sum(1 for row in anchor_rows if float(row.get("opaque_automation_penalty") or 0) > 0)
    )
    features["relevant_opaque_automation_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if float(row.get("opaque_automation_penalty") or 0) > 0
            and row.get("is_relevant")
        )
    )
    features["nonlinear_arith_anchor_count"] = float(
        sum(1 for row in anchor_rows if "nonlinear_arith" in str(row.get("text") or ""))
    )
    features["relevant_nonlinear_arith_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if "nonlinear_arith" in str(row.get("text") or "")
            and row.get("is_relevant")
        )
    )
    features["assert_by_compute_only_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "assert_by"
            and "compute_only" in str(row.get("text") or "")
        )
    )
    features["relevant_assert_by_compute_only_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "assert_by"
            and "compute_only" in str(row.get("text") or "")
            and row.get("is_relevant")
        )
    )
    features["assert_by_nonlinear_arith_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "assert_by"
            and "nonlinear_arith" in str(row.get("text") or "")
        )
    )
    features["relevant_assert_by_nonlinear_arith_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "assert_by"
            and "nonlinear_arith" in str(row.get("text") or "")
            and row.get("is_relevant")
        )
    )
    features["assert_by_bit_vector_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "assert_by" and "bit_vector" in str(row.get("text") or "")
        )
    )
    features["empty_by_block_anchor_count"] = float(
        sum(1 for row in anchor_rows if re.search(r"\bby\s*\{\s*\}", str(row.get("text") or "")))
    )
    features["reveal_with_fuel_anchor_count"] = float(
        sum(
            1
            for row in anchor_rows
            if row.get("kind") == "reveal" and "reveal_with_fuel" in str(row.get("text") or "")
        )
    )
    features["anchor_extensional_eq_count"] = float(
        sum(1 for row in anchor_rows if "=~=" in str(row.get("text") or ""))
    )
    features["relevant_anchor_extensional_eq_count"] = float(
        sum(
            1
            for row in anchor_rows
            if "=~=" in str(row.get("text") or "") and row.get("is_relevant")
        )
    )
    features["anchor_quantifier_count"] = float(
        sum(
            1
            for row in anchor_rows
            if re.search(r"\b(?:forall|exists)\b", str(row.get("text") or ""))
        )
    )
    features["relevant_anchor_quantifier_count"] = float(
        sum(
            1
            for row in anchor_rows
            if re.search(r"\b(?:forall|exists)\b", str(row.get("text") or ""))
            and row.get("is_relevant")
        )
    )
    features["anchor_sequence_op_count"] = float(
        sum(
            1
            for row in anchor_rows
            if re.search(r"\.(?:subrange|take|skip|len)\s*\(", str(row.get("text") or ""))
        )
    )
    features["relevant_anchor_sequence_op_count"] = float(
        sum(
            1
            for row in anchor_rows
            if re.search(r"\.(?:subrange|take|skip|len)\s*\(", str(row.get("text") or ""))
            and row.get("is_relevant")
        )
    )
    features["anchor_arithmetic_op_count"] = float(
        sum(
            1
            for row in anchor_rows
            if re.search(r"[%*/+\-]", str(row.get("text") or ""))
        )
    )
    features["relevant_anchor_arithmetic_op_count"] = float(
        sum(
            1
            for row in anchor_rows
            if re.search(r"[%*/+\-]", str(row.get("text") or ""))
            and row.get("is_relevant")
        )
    )
    features.update(
        _scaffold_structure_features(
            content,
            anchor_rows=anchor_rows,
            anchors=anchors,
            affected_symbols=symbols,
        )
    )
    return features


def _pairwise_row(
    pair_id: str,
    event_id: str,
    a: dict[str, Any],
    b: dict[str, Any],
    a_label_score: float,
    b_label_score: float,
    *,
    label_strategy: str,
) -> dict[str, Any]:
    effort_a = _number(a.get("repair_effort_score"))
    effort_b = _number(b.get("repair_effort_score"))
    patch_added_a = _number(a.get("patch_added_lines")) or 0.0
    patch_added_b = _number(b.get("patch_added_lines")) or 0.0
    patch_deleted_a = _number(a.get("patch_deleted_lines")) or 0.0
    patch_deleted_b = _number(b.get("patch_deleted_lines")) or 0.0
    proof_diff_a = _number(a.get("proof_diff_lines"))
    proof_diff_b = _number(b.get("proof_diff_lines"))
    repair_audit_fields = [
        "repair_raw_changed_lines",
        "repair_nontrivial_changed_lines",
        "repair_contract_surface_changed_lines",
        "repair_exec_body_changed_lines",
        "repair_proof_adaptation_changed_lines",
        "repair_scaffold_changed_lines",
        "repair_proof_context_changed_lines",
        "repair_unclassified_changed_lines",
    ]
    row: dict[str, Any] = {
        "task": a["task"],
        "pair_id": pair_id,
        "event_id": event_id,
        "event_type": a["event_type"],
        "label_a_better": int(a_label_score < b_label_score),
        "label_strategy": label_strategy,
        "label_score_a": a_label_score,
        "label_score_b": b_label_score,
        "label_score_gap": abs(a_label_score - b_label_score),
        "relative_label_gap": _relative_gap(a_label_score, b_label_score),
        "effort_a": effort_a,
        "effort_b": effort_b,
        "effort_gap": abs(effort_a - effort_b)
        if effort_a is not None and effort_b is not None
        else None,
        "relative_effort_gap": _relative_gap(effort_a, effort_b)
        if effort_a is not None and effort_b is not None
        else None,
        "patch_added_a": patch_added_a,
        "patch_added_b": patch_added_b,
        "patch_deleted_a": patch_deleted_a,
        "patch_deleted_b": patch_deleted_b,
        "proof_diff_lines_a": proof_diff_a,
        "proof_diff_lines_b": proof_diff_b,
        "pre_repair_success_a": a.get("pre_repair_success"),
        "pre_repair_success_b": b.get("pre_repair_success"),
        "input_sha256_a": a["input_sha256"],
        "input_sha256_b": b["input_sha256"],
    }
    for field in repair_audit_fields:
        short = field.removeprefix("repair_")
        row[f"{short}_a"] = _number(a.get(field))
        row[f"{short}_b"] = _number(b.get(field))
    a_features = a["features"]
    b_features = b["features"]
    for key in sorted(set(a_features) | set(b_features)):
        av = _feature_number(a_features.get(key))
        bv = _feature_number(b_features.get(key))
        row[f"delta_{key}"] = av - bv
    for key in EVENT_ATOMIC_FEATURES:
        row[key] = a_features.get(key, 0.0)
    row[f"event_type_{str(a['event_type']).replace('-', '_')}"] = 1.0
    return row


def _label_score(row: dict[str, Any], label_strategy: str) -> float | None:
    if label_strategy == "repair_effort":
        return _number(row.get("repair_effort_score"))
    if label_strategy in {"patch_changed_lines", "proof_diff_lines"}:
        return _number(row.get("proof_diff_lines"))
    if label_strategy in PROOF_ADAPTATION_LABELS:
        if row.get("pre_repair_success") is True:
            return 0.0
        return _number(row.get("repair_proof_adaptation_changed_lines"))
    if label_strategy == "scaffold_changed_lines":
        return _number(row.get("repair_scaffold_changed_lines"))
    if label_strategy == "patch_added_deleted":
        added = _number(row.get("patch_added_lines"))
        deleted = _number(row.get("patch_deleted_lines"))
        if added is None or deleted is None:
            return None
        return added + deleted
    raise ValueError(f"Unknown proof selection label strategy: {label_strategy}")


def _relative_gap(left: float | None, right: float | None) -> float | None:
    if left is None or right is None:
        return None
    return abs(left - right) / max(abs(left), abs(right), 1e-9)


def _is_model_feature_name(name: str) -> bool:
    stripped = _strip_delta(name)
    if stripped.startswith("event_"):
        return False
    return stripped not in MIXED_OR_DERIVED_INPUT_DENYLIST


def _is_forbidden_model_feature_name(name: str) -> bool:
    stripped = _strip_delta(name)
    if stripped in MIXED_OR_DERIVED_INPUT_DENYLIST:
        return True
    lowered = stripped.lower()
    return any(token in lowered for token in OUTCOME_LEAKAGE_DENYLIST)


def _strip_delta(name: str) -> str:
    return name.removeprefix("delta_")


def _load_event_json(item: dict[str, Any], trial_dir: Path) -> dict[str, Any]:
    for path in [
        trial_dir / "event.json",
        Path(str(item.get("event_dir") or "")) / "event.json",
    ]:
        if path.is_file():
            return _read_json(path)
    return {}


def _load_event_patch(item: dict[str, Any], trial_dir: Path) -> str:
    event_dir = Path(str(item.get("event_dir") or ""))
    patch = event_dir / "patch.diff"
    if patch.is_file():
        return patch.read_text(encoding="utf-8")
    return ""


def _scaffold_structure_features(
    content: str,
    *,
    anchor_rows: list[dict[str, Any]],
    anchors: list[Any],
    affected_symbols: set[str],
) -> dict[str, float]:
    proof_spans = [
        span
        for span in _function_spans_light(content)
        if span["kind"] == "proof"
    ]
    proof_lines = _proof_context_lines(content, proof_spans)
    let_bindings = _proof_let_bindings(content, proof_spans)
    affected_line_numbers = _affected_symbol_line_numbers(content, affected_symbols)
    anchor_line_numbers = [int(anchor.line) for anchor in anchors if getattr(anchor, "line", 0)]
    nearest_distance = _nearest_line_distance(anchor_line_numbers, affected_line_numbers)
    anchor_texts = [str(row.get("text") or "") for row in anchor_rows]

    return {
        "proof_function_call_count": float(_proof_function_call_count(content)),
        "proof_recursive_call_count": float(_proof_recursive_call_count(content)),
        "proof_fn_return_value_count": float(
            _count(r"\bproof\s+fn\b[^{;]*->", content, flags=re.DOTALL)
        ),
        "proof_decreases_count": float(
            sum(1 for line in proof_lines if re.search(r"\bdecreases\b", line))
        ),
        "proof_case_split_count": float(
            sum(1 for line in proof_lines if re.search(r"\b(?:if|match)\b", line))
        ),
        "let_binding_in_proof_count": float(len(let_bindings)),
        "affected_symbol_in_let_binding_count": float(
            sum(
                1
                for _, line in let_bindings
                if _token_occurrences(line, affected_symbols) > 0
            )
        ),
        "witness_variable_reuse_count": float(
            _witness_variable_reuse_count(content, let_bindings)
        ),
        "collection_equality_anchor_count": float(
            sum(1 for text in anchor_texts if _is_collection_equality_anchor(text))
        ),
        "relevant_collection_equality_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if row.get("is_relevant")
                and _is_collection_equality_anchor(str(row.get("text") or ""))
            )
        ),
        "event_symbol_collection_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if _is_collection_equality_anchor(str(row.get("text") or ""))
                and (
                    row.get("event_token_hits")
                    or row.get("affected_function_hit")
                )
            )
        ),
        "semantic_bridge_anchor_count": float(
            sum(1 for text in anchor_texts if _is_semantic_bridge_anchor(text))
        ),
        "relevant_semantic_bridge_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if row.get("is_relevant")
                and _is_semantic_bridge_anchor(str(row.get("text") or ""))
            )
        ),
        "old_to_new_literal_bridge_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if row.get("old_literal_hits") and row.get("new_literal_hits")
            )
        ),
        "bounded_forall_anchor_count": float(
            sum(1 for text in anchor_texts if _is_bounded_forall_anchor(text))
        ),
        "relevant_bounded_forall_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if row.get("is_relevant")
                and _is_bounded_forall_anchor(str(row.get("text") or ""))
            )
        ),
        "induction_step_anchor_count": float(
            sum(1 for text in anchor_texts if _is_induction_step_anchor(text))
        ),
        "relevant_induction_step_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if row.get("is_relevant")
                and _is_induction_step_anchor(str(row.get("text") or ""))
            )
        ),
        "multiplicative_factorization_anchor_count": float(
            sum(1 for text in anchor_texts if _is_multiplicative_factor_anchor(text))
        ),
        "relevant_multiplicative_factorization_anchor_count": float(
            sum(
                1
                for row in anchor_rows
                if row.get("is_relevant")
                and _is_multiplicative_factor_anchor(str(row.get("text") or ""))
            )
        ),
        "repeated_magic_literal_anchor_occurrence_count": float(
            _repeated_numeric_literal_occurrences(anchor_texts)
        ),
        "affected_symbol_line_count": float(len(affected_line_numbers)),
        "anchor_line_count": float(len(anchor_line_numbers)),
        "nearest_anchor_to_affected_symbol_distance": float(nearest_distance),
        "has_anchor_within_5_lines_of_affected_symbol": float(nearest_distance <= 5),
        "has_anchor_within_10_lines_of_affected_symbol": float(nearest_distance <= 10),
    }


def _repair_diff_burden(before: str, after: str) -> dict[str, int]:
    before_lines = before.splitlines()
    after_lines = after.splitlines()
    before_kinds, before_contract_lines, before_proof_lines = _analyze_verus_line_contexts(before)
    after_kinds, after_contract_lines, after_proof_lines = _analyze_verus_line_contexts(after)
    counts: Counter[str] = Counter()
    matcher = difflib.SequenceMatcher(None, before_lines, after_lines, autojunk=False)
    for tag, i1, i2, j1, j2 in matcher.get_opcodes():
        if tag == "equal":
            continue
        for index in range(i1, i2):
            line_no = index + 1
            _accumulate_repair_line(
                before_lines[index],
                before_kinds.get(line_no),
                line_no in before_contract_lines,
                line_no in before_proof_lines,
                counts,
            )
        for index in range(j1, j2):
            line_no = index + 1
            _accumulate_repair_line(
                after_lines[index],
                after_kinds.get(line_no),
                line_no in after_contract_lines,
                line_no in after_proof_lines,
                counts,
            )

    nontrivial = counts["nontrivial_changed_lines"]
    classified = (
        counts["contract_surface_changed_lines"]
        + counts["exec_body_changed_lines"]
        + counts["proof_adaptation_changed_lines"]
    )
    counts["unclassified_changed_lines"] = max(0, nontrivial - classified)
    return {
        "raw_changed_lines": counts["raw_changed_lines"],
        "nontrivial_changed_lines": nontrivial,
        "contract_surface_changed_lines": counts["contract_surface_changed_lines"],
        "exec_body_changed_lines": counts["exec_body_changed_lines"],
        "proof_adaptation_changed_lines": counts["proof_adaptation_changed_lines"],
        "scaffold_changed_lines": counts["scaffold_changed_lines"],
        "proof_context_changed_lines": counts["proof_context_changed_lines"],
        "unclassified_changed_lines": counts["unclassified_changed_lines"],
    }


def compute_repair_diff_burden(before: str, after: str) -> dict[str, int]:
    return _repair_diff_burden(before, after)


def extract_verus_proof_text(content: str) -> str:
    """Extract proof-body and proof-scaffold lines from a Verus file (comment-free, excluding contracts)."""
    cleaned_lines = _strip_comments_and_strings_preserving_lines(content)
    _, contract_lines, proof_lines = _analyze_verus_line_contexts(content)
    selected: list[str] = []
    for line_no, cleaned in enumerate(cleaned_lines, start=1):
        stripped = cleaned.strip()
        if not stripped or line_no in contract_lines:
            continue
        if line_no in proof_lines or _is_proof_scaffold_repair_line(stripped):
            selected.append(stripped)
    return "\n".join(selected)


def _accumulate_repair_line(
    raw_line: str,
    function_kind: str | None,
    contract_context: bool,
    proof_context: bool,
    counts: Counter[str],
) -> None:
    line = raw_line.strip()
    counts["raw_changed_lines"] += 1
    if not _is_nontrivial_repair_line(line):
        return
    counts["nontrivial_changed_lines"] += 1
    if contract_context or (function_kind == "spec") or (
        not proof_context and _is_contract_surface_repair_line(line)
    ):
        counts["contract_surface_changed_lines"] += 1
        return
    scaffold = _is_proof_scaffold_repair_line(line)
    if scaffold:
        counts["scaffold_changed_lines"] += 1
    if proof_context or function_kind == "proof":
        counts["proof_context_changed_lines"] += 1
    if scaffold or proof_context or function_kind == "proof":
        counts["proof_adaptation_changed_lines"] += 1
        return
    if function_kind == "exec":
        counts["exec_body_changed_lines"] += 1


def _is_nontrivial_repair_line(line: str) -> bool:
    if not line or line.startswith("//") or line.startswith("/*") or line.startswith("*"):
        return False
    return line not in {"{", "}", "};", ");", ",", ";", "verus! {", "proof {"}


def _is_contract_surface_repair_line(line: str) -> bool:
    return bool(
        re.search(
            r"\b(?:requires|ensures|recommends|spec\s+fn|open\s+spec\s+fn|closed\s+spec\s+fn)\b",
            line,
        )
        or re.search(
            r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:broadcast\s+)?(?:open\s+|closed\s+)?(?:spec\s+|proof\s+|exec\s+)?(?:unsafe\s+)?fn\b",
            line,
        )
    )


def _is_proof_scaffold_repair_line(line: str) -> bool:
    return bool(
        re.search(
            r"\b(?:assert|invariant|decreases|calc|reveal|reveal_with_fuel|choose|forall|exists|by|ghost|tracked|proof|use_type_invariant|broadcast\s+use)\b",
            line,
        )
        or re.search(r"(?:\blemma_[A-Za-z0-9_]*|::lemma_[A-Za-z0-9_]*|\bvstd::.*lemma)", line)
    )


_FN_DECL_RE = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?"
    r"(?:broadcast\s+)?(?:uninterp\s+)?"
    r"(?:(?:open|closed)\s+)?"
    r"(?:(?P<mode>spec|proof|exec)\s+)?"
    r"(?:unsafe\s+|const\s+|async\s+)*"
    r"fn\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)\b"
)
_INLINE_PROOF_START_RE = re.compile(
    r"\b(?:proof\s*\{|by\s*(?:\([^)]*\)\s*)?\{|calc!\s*\{)"
)
_PROOF_STMT_START_RE = re.compile(
    r"^\s*(?:assert|invariant|decreases|reveal|reveal_with_fuel|broadcast\s+use|let\s+(?:ghost|tracked))\b"
)


def _strip_comments_and_strings_preserving_lines(content: str) -> list[str]:
    """Strip Rust/Verus line comments, nested block comments, and string/char literals while preserving line count."""
    out: list[str] = []
    i = 0
    n = len(content)
    block_depth = 0
    in_string = False
    while i < n:
        ch = content[i]
        nxt = content[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  " if nxt != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "/":
            while i < n and content[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "*":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        if ch == "'" and i + 2 < n:
            # Char literal like '{' or '\n', NOT a Rust lifetime like 'a
            if nxt == "\\" and i + 3 < n and content[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if nxt != "'" and content[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out).splitlines()


def _analyze_verus_line_contexts(
    content: str,
) -> tuple[dict[int, str], set[int], set[int]]:
    """Return (line_function_kinds, contract_lines, proof_context_lines) using comment/string-safe brace tracking."""
    cleaned_lines = _strip_comments_and_strings_preserving_lines(content)
    line_kinds: dict[int, str] = {}
    contract_lines: set[int] = set()
    proof_lines: set[int] = set()

    brace_depth = 0
    # Function state: (kind, header_done, body_start_depth, paren_depth)
    fn_kind: str | None = None
    fn_in_body = False
    fn_body_depth = 0
    fn_paren_depth = 0
    # Nested inline proof block stack (brace depths where proof blocks opened)
    proof_block_depths: list[int] = []
    # Multi-line proof statement inside exec body (e.g., assert(...\n...);)
    in_proof_stmt = False
    proof_stmt_paren = 0

    for line_no, line in enumerate(cleaned_lines, start=1):
        stripped = line.strip()

        if fn_kind is None:
            match = _FN_DECL_RE.match(line)
            if match:
                mode = match.group("mode")
                fn_kind = mode if mode in ("spec", "proof") else "exec"
                fn_in_body = False
                fn_paren_depth = 0

        if fn_kind is not None:
            line_kinds[line_no] = fn_kind

        if fn_kind is not None and not fn_in_body:
            contract_lines.add(line_no)
            # Scan characters on this header line to find when the body `{` begins
            for idx, ch in enumerate(line):
                if ch == "(":
                    fn_paren_depth += 1
                elif ch == ")":
                    fn_paren_depth = max(0, fn_paren_depth - 1)
                elif ch == ";" and fn_paren_depth == 0:
                    # Bodyless trait/extern fn declaration
                    fn_kind = None
                    fn_in_body = False
                    break
                elif ch == "{":
                    brace_depth += 1
                    if fn_paren_depth == 0 and not fn_in_body:
                        # Distinguish body `{` from struct literal `Foo {` or `forall|...| {` in requires/ensures
                        prefix = line[:idx].rstrip()
                        if not re.search(r"(?:\b(?:if|match|else|by|forall|exists)|=>|::|\b[A-Z][A-Za-z0-9_]*)$", prefix):
                            fn_in_body = True
                            fn_body_depth = brace_depth
                            if fn_kind == "proof":
                                proof_block_depths.append(fn_body_depth)
                elif ch == "}":
                    brace_depth = max(0, brace_depth - 1)
                    if fn_in_body and brace_depth < fn_body_depth:
                        while proof_block_depths and proof_block_depths[-1] >= fn_body_depth:
                            proof_block_depths.pop()
                        fn_kind = None
                        fn_in_body = False
            continue

        # Inside function body (or top-level)
        opens_inline_proof = bool(_INLINE_PROOF_START_RE.search(line))
        starts_proof_stmt = (
            fn_kind == "exec"
            and not proof_block_depths
            and bool(_PROOF_STMT_START_RE.match(line))
        )
        if starts_proof_stmt:
            in_proof_stmt = True
            proof_stmt_paren = 0

        if proof_block_depths or fn_kind == "proof" or opens_inline_proof or in_proof_stmt:
            proof_lines.add(line_no)

        # Update brace & paren depths across the line
        for idx, ch in enumerate(line):
            if in_proof_stmt:
                if ch == "(":
                    proof_stmt_paren += 1
                elif ch == ")":
                    proof_stmt_paren = max(0, proof_stmt_paren - 1)
                elif ch == ";" and proof_stmt_paren == 0:
                    in_proof_stmt = False
            if ch == "{":
                brace_depth += 1
                prefix = line[: idx + 1]
                if _INLINE_PROOF_START_RE.search(prefix) and (
                    not proof_block_depths or proof_block_depths[-1] < brace_depth
                ):
                    proof_block_depths.append(brace_depth)
                    in_proof_stmt = False
            elif ch == "}":
                while proof_block_depths and brace_depth <= proof_block_depths[-1]:
                    proof_block_depths.pop()
                brace_depth = max(0, brace_depth - 1)
                if fn_kind is not None and fn_in_body and brace_depth < fn_body_depth:
                    fn_kind = None
                    fn_in_body = False
                    proof_block_depths.clear()
                    in_proof_stmt = False
        if in_proof_stmt and proof_stmt_paren == 0 and stripped.endswith((";", "{")):
            in_proof_stmt = False

    return line_kinds, contract_lines, proof_lines


def _line_function_kinds(content: str) -> dict[int, str]:
    line_kinds, _, _ = _analyze_verus_line_contexts(content)
    return line_kinds


def _line_contract_contexts(content: str) -> set[int]:
    _, contract_lines, _ = _analyze_verus_line_contexts(content)
    return contract_lines


def _function_spans_light(content: str) -> list[dict[str, object]]:
    cleaned_lines = _strip_comments_and_strings_preserving_lines(content)
    spans: list[dict[str, object]] = []
    current: dict[str, object] | None = None
    depth = 0
    seen_body = False
    paren_depth = 0
    for line_no, line in enumerate(cleaned_lines, start=1):
        if current is None:
            match = _FN_DECL_RE.match(line)
            if not match:
                continue
            mode = match.group("mode")
            kind = mode if mode in ("spec", "proof") else "exec"
            current = {
                "start": line_no,
                "name": match.group("name"),
                "kind": kind,
            }
            seen_body = False
            depth = 0
            paren_depth = 0

        for idx, ch in enumerate(line):
            if not seen_body:
                if ch == "(":
                    paren_depth += 1
                elif ch == ")":
                    paren_depth = max(0, paren_depth - 1)
                elif ch == ";" and paren_depth == 0:
                    current = None
                    break
                elif ch == "{" and paren_depth == 0:
                    prefix = line[:idx].rstrip()
                    if not re.search(r"(?:\b(?:if|match|else|by|forall|exists)|=>|::|\b[A-Z][A-Za-z0-9_]*)$", prefix):
                        seen_body = True
                        depth = 1
            else:
                if ch == "{":
                    depth += 1
                elif ch == "}":
                    depth -= 1
                    if depth <= 0:
                        current["end"] = line_no
                        spans.append(current)
                        current = None
                        seen_body = False
                        depth = 0
                        break
    if current is not None:
        current["end"] = len(cleaned_lines)
        spans.append(current)
    return spans


def _proof_context_lines(content: str, proof_spans: list[dict[str, object]]) -> list[str]:
    lines = content.splitlines()
    proof_lines: list[str] = []
    for span in proof_spans:
        for index in range(int(span["start"]) - 1, int(span["end"])):
            if 0 <= index < len(lines):
                proof_lines.append(lines[index].strip())
    return proof_lines


def _proof_let_bindings(
    content: str,
    proof_spans: list[dict[str, object]],
) -> list[tuple[str, str]]:
    bindings: list[tuple[str, str]] = []
    for line in _proof_context_lines(content, proof_spans):
        match = re.search(r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\b", line)
        if match:
            bindings.append((match.group(1), line))
    return bindings


def _proof_function_call_count(content: str) -> int:
    names = {
        match.group(1)
        for match in re.finditer(r"\bproof\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)", content)
    }
    total = 0
    for name in names:
        total += max(0, len(re.findall(rf"\b{re.escape(name)}\s*\(", content)) - 1)
    return total


def _proof_recursive_call_count(content: str) -> int:
    total = 0
    lines = content.splitlines()
    for span in _function_spans_light(content):
        if span["kind"] != "proof":
            continue
        name = str(span["name"])
        body = "\n".join(lines[int(span["start"]) - 1 : int(span["end"])])
        total += max(0, len(re.findall(rf"\b{re.escape(name)}\s*\(", body)) - 1)
    return total


def _witness_variable_reuse_count(
    content: str,
    let_bindings: list[tuple[str, str]],
) -> int:
    total = 0
    for name, _ in let_bindings:
        total += max(0, len(re.findall(rf"\b{re.escape(name)}\b", content)) - 1)
    return total


def _affected_symbol_line_numbers(content: str, symbols: set[str]) -> list[int]:
    if not symbols:
        return []
    lines = []
    for line_no, line in enumerate(content.splitlines(), start=1):
        if _token_occurrences(line, symbols) > 0:
            lines.append(line_no)
    return lines


def _nearest_line_distance(left: list[int], right: list[int]) -> int:
    if not left or not right:
        return 1000
    return min(abs(a - b) for a in left for b in right)


def _is_collection_equality_anchor(text: str) -> bool:
    return bool(
        "=~=" in text
        or re.search(
            r"\.(?:to_set|subrange|take|skip|contains|insert|remove|push|len)\s*\(",
            text,
        )
        or re.search(r"\b(?:Seq|Set|Map)\b", text)
    )


def _is_semantic_bridge_anchor(text: str) -> bool:
    return bool(
        re.search(r"(?:==>|<==>|=~=|==|!=|<=|>=)", text)
        and re.search(r"[A-Za-z_][A-Za-z0-9_]*", text)
    )


def _is_bounded_forall_anchor(text: str) -> bool:
    return bool(
        re.search(r"\bforall\b", text)
        and re.search(r"(?:<=|<|\.len\s*\(|nat|int|usize)", text)
    )


def _is_induction_step_anchor(text: str) -> bool:
    return bool(
        re.search(r"\b(?:decreases|induct|recursive)\b", text)
        or re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\s*[+-]\s*1\b", text)
        or re.search(r"\.len\s*\(\)\s*-\s*1", text)
    )


def _is_multiplicative_factor_anchor(text: str) -> bool:
    return bool(
        re.search(r"(?:==|=~=|<=|>=)", text)
        and re.search(r"[*%/]", text)
    )


def _repeated_numeric_literal_occurrences(anchor_texts: list[str]) -> int:
    counter: Counter[str] = Counter()
    for text in anchor_texts:
        for literal in re.findall(r"0x[0-9A-Fa-f_]+|\b\d+[A-Za-z0-9_]*\b", text):
            normalized = re.sub(r"(u64|u32|usize|int|nat)$", "", literal.replace("_", ""))
            counter[normalized] += 1
    return sum(count for count in counter.values() if count > 1)


def _normalized_proof_hash(content: str) -> str:
    code = "\n".join(line.split("//", 1)[0] for line in content.splitlines())
    normalized = re.sub(r"\s+", "", code)
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def _looks_exec_line(line: str) -> bool:
    return bool(re.search(r"\b(let|if|else|while|match|return)\b|=", line))


def _looks_spec_line(line: str) -> bool:
    return bool(re.search(r"\b(requires|ensures|spec\s+fn|open\s+spec\s+fn)\b", line))


def _looks_proof_line(line: str) -> bool:
    return bool(re.search(r"\b(assert|invariant|proof\s+fn|lemma_|calc|reveal)\b", line))


def _token_occurrences(text: str, tokens: set[str]) -> int:
    if not tokens:
        return 0
    total = 0
    for token in tokens:
        total += len(re.findall(rf"\b{re.escape(token)}\b", text))
    return total


def _literal_occurrences(text: str, literals: set[str]) -> int:
    if not literals:
        return 0
    total = 0
    for literal in literals:
        total += len(re.findall(rf"\b{re.escape(literal)}(?:u64|u32|usize|int|nat)?\b", text))
    return total


def _count(pattern: str, text: str, *, flags: int = 0) -> float:
    return float(len(re.findall(pattern, text or "", flags=flags)))


def _number(value: Any) -> float | None:
    return float(value) if isinstance(value, int | float) and not isinstance(value, bool) else None


def _feature_number(value: Any) -> float:
    if isinstance(value, bool):
        return float(value)
    if isinstance(value, int | float):
        if math.isnan(float(value)) or math.isinf(float(value)):
            return 0.0
        return float(value)
    return 0.0


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))
