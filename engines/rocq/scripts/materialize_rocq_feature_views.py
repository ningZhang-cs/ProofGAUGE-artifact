#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any


FAMILY_FEATURES: dict[str, tuple[str, ...]] = {
    "size_and_layout_core": (
        "delta_nonempty_lines",
        "delta_proof_density",
        "delta_proof_lines",
        "delta_total_lines",
    ),
    "annotation_surface": (
        "delta_comment_lines",
    ),
    "modularity_surface": (
        "delta_proof_count",
        "delta_statement_lines",
        "delta_theorem_count",
    ),
    "lexical_complexity": (
        "delta_proof_unique_token_count",
    ),
    "explicit_tactic_atoms": (
        "delta_assert_count",
        "delta_destruct_count",
        "delta_induction_count",
        "delta_rewrite_count",
        "delta_scaffolding_tactic_count",
    ),
    "tactic_control_flow": (
        "delta_proof_bullet_count",
        "delta_proof_semicolon_count",
        "delta_tactic_step_count",
        "delta_tactical_chain_count",
    ),
    "automation_atoms": (
        "delta_automation_tactic_count",
        "delta_custom_ltac_count",
        "delta_opaque_tactical_count",
    ),
    "dependency_atoms": (
        "delta_hint_count",
        "delta_import_count",
        "delta_lemma_reference_count",
        "delta_module_count",
        "delta_section_count",
    ),
    "event_interaction": (
        "delta_changed_symbol_in_proof_count",
        "delta_changed_symbol_in_statement_count",
        "delta_event_statement_token_coverage",
        "delta_event_statement_token_overlap_count",
        "delta_theorem_name_in_proof_count",
    ),
    "event_control": (
        "event_type_boundary-case-support",
        "event_type_contract-evolution",
        "event_type_exec-behavior-evolution",
        "event_type_representation-refactoring",
    ),
    "composite_scores": (
        "delta_automation_opacity_score",
        "delta_dependency_proxy_score",
        "delta_structural_scaffold_score",
    ),
}


VIEWS = ("all", *FAMILY_FEATURES.keys(), *(f"drop_{family}" for family in FAMILY_FEATURES))


def main() -> None:
    parser = argparse.ArgumentParser(description="Write feature-view datasets.")
    parser.add_argument("--dataset-json", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--prefix", default="rocq")
    args = parser.parse_args()

    dataset = _read_json(args.dataset_json)
    partition = _validate_disjoint_partition(list(dataset["feature_names"]))
    args.output_dir.mkdir(parents=True, exist_ok=True)
    manifest: dict[str, Any] = {
        "source": str(args.dataset_json.resolve()),
        "partition": partition,
        "views": {},
    }
    for view in VIEWS:
        features = _select_features(dataset["feature_names"], view)
        payload = {
            **dataset,
            "audit": {
                **dataset.get("audit", {}),
                "feature_view": view,
                "source_feature_count": len(dataset["feature_names"]),
                "feature_count": len(features),
            },
            "feature_names": features,
        }
        path = args.output_dir / f"{args.prefix}.{view}.json"
        path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        manifest["views"][view] = {
            "path": str(path),
            "feature_count": len(features),
        }
    manifest_path = args.output_dir / f"{args.prefix}.feature_views_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(json.dumps(manifest, indent=2))


def _select_features(features: list[str], view: str) -> list[str]:
    if view == "all":
        return list(features)
    if view.startswith("drop_"):
        family = view.removeprefix("drop_")
        family_features = set(FAMILY_FEATURES[family])
        return [feature for feature in features if feature not in family_features]
    if view in FAMILY_FEATURES:
        return [feature for feature in features if _in_family(feature, view)]
    raise ValueError(f"Unknown feature view: {view}")


def _in_family(feature: str, family: str) -> bool:
    return feature in FAMILY_FEATURES[family]


def _validate_disjoint_partition(features: list[str]) -> dict[str, Any]:
    assigned: dict[str, list[str]] = {feature: [] for feature in features}
    for family, family_features in FAMILY_FEATURES.items():
        duplicates = sorted({
            feature for feature in family_features if family_features.count(feature) > 1
        })
        if duplicates:
            raise ValueError(f"Duplicate features in {family}: {duplicates}")
        for feature in family_features:
            if feature in assigned:
                assigned[feature].append(family)

    unassigned = sorted(feature for feature, families in assigned.items() if not families)
    overlaps = {
        feature: families
        for feature, families in sorted(assigned.items())
        if len(families) > 1
    }
    if unassigned or overlaps:
        raise ValueError(
            "Feature families must form a strict disjoint partition. "
            f"unassigned={unassigned}, overlaps={overlaps}"
        )
    return {
        family: [feature for feature in features if feature in FAMILY_FEATURES[family]]
        for family in FAMILY_FEATURES
    }


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
