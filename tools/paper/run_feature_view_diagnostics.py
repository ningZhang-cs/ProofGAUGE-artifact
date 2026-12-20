#!/usr/bin/env python3
"""Reproduce Table IV and Fig. 7 feature-view diagnostics using the exact Table II
(endpoint_model_comparison.py) task-held-out splits and Option B model suite.

Usage:
    python tools/paper/run_feature_view_diagnostics.py
    python tools/paper/run_feature_view_diagnostics.py --verify
"""
from __future__ import annotations

import argparse
import csv
import sys
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO = SCRIPT_DIR.parents[1]
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import endpoint_model_comparison as emc  # noqa: E402

OUT_DIR = REPO / "data/frozen/paper-results/feature-diagnostics"

VIEWS: list[tuple[str, str]] = [
    ("Size and layout", "size_and_layout"),
    ("Proof scaffold", "structure_only_v2"),
    ("Event linkage", "event_interaction_only_v2"),
    ("All proof features", "full_atomic_v2"),
    ("All proof + event features", "full_atomic_v2_plus_event_controls"),
]

MODEL_DISPLAY: dict[str, str] = {
    "prob_logistic_l2": "Logistic",
    "prob_random_forest": "RF clf.",
    "prob_extra_trees": "ExtraTrees",
    "prob_hist_gradient_boosting": "HGB clf.",
    "reg_ridge": "Ridge reg.",
    "reg_random_forest": "RF reg.",
    "reg_extra_trees": "ET reg.",
    "reg_hist_gradient_boosting": "HGB reg.",
    "choose_fewer_proof_tokens": "Token-greedy",
}


def _display_name(model_name: str) -> str:
    return MODEL_DISPLAY.get(model_name, model_name)


def _format_summary_row(
    view_label: str,
    internal: str,
    arm_label: str,
    candidates: list[dict[str, Any]],
) -> dict[str, Any]:
    best_reg = max(
        candidates,
        key=lambda m: (float(m["regret_reduction_vs_random"]), float(m["auc"])),
    )
    best_auc = max(
        candidates,
        key=lambda m: (float(m["auc"]), float(m["regret_reduction_vs_random"])),
    )
    learned_feats = [int(m["features"]) for m in candidates if int(m["features"]) > 0]
    features = learned_feats[0] if learned_feats else int(best_reg["features"])
    return {
        "View": view_label,
        "Internal": internal,
        "Arm": arm_label,
        "Best by Reg.": _display_name(str(best_reg["model"])),
        "Features": features,
        "Acc": float(best_reg["pairwise_choice_accuracy"]),
        "AUC": float(best_reg["auc"]),
        "Cost": float(best_reg["mean_selected_cost"]),
        "Reg.": float(best_reg["regret_reduction_vs_random"]),
        "Best by AUC": _display_name(str(best_auc["model"])),
        "Best AUC": float(best_auc["auc"]),
        "AUC-model Reg.": float(best_auc["regret_reduction_vs_random"]),
    }


def _write_csv(path: Path, fieldnames: list[str], rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        for row in rows:
            writer.writerow(row)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=10)
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--seed", type=int, default=20260627)
    parser.add_argument("--feature-dir", type=Path, default=emc.DEFAULT_FEATURE_DIR)
    parser.add_argument("--verus-root", type=Path, default=emc.VERUS_ROOT)
    parser.add_argument(
        "--verus-repair-dirs",
        default=",".join(emc.DEFAULT_VERUS_REPAIR_DIRS),
    )
    parser.add_argument("--rocq-root", type=Path, default=emc.ROCQ_ROOT)
    parser.add_argument("--rocq-repairs", type=Path, default=emc.DEFAULT_ROCQ_REPAIRS)
    parser.add_argument("--rocq-label-analysis", type=Path, default=emc.DEFAULT_ROCQ_LABEL_ANALYSIS)
    parser.add_argument("--out-dir", type=Path, default=OUT_DIR)
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Compare recomputed learned-only summary against frozen CSV without writing.",
    )
    args = parser.parse_args()

    datasets = emc.load_endpoint_datasets(args)
    models = emc.model_suite(args.seed)
    ple_endpoint = [ep for ep in emc.ENDPOINTS if ep.name == "proof_local_edits"][0]

    all_rows: list[dict[str, Any]] = []
    learned_rows: list[dict[str, Any]] = []
    et_rf_rows: list[dict[str, Any]] = []

    for view_label, internal in VIEWS:
        for arm, arm_label in (("rocq", "Rocq"), ("verus", "Verus")):
            ds = datasets[arm]
            rows = emc.endpoint_rows(ds["rows"], ple_endpoint.name)
            res = emc.evaluate_endpoint(
                arm=arm,
                endpoint=ple_endpoint,
                dataset=ds,
                rows=rows,
                view=internal,
                models=models,
                repeats=args.repeats,
                folds=args.folds,
                seed=args.seed,
            )
            metrics = res["metrics"]
            learned = [m for m in metrics if m["kind"] in ("classification", "regression")]
            with_greedy = learned + [
                m for m in metrics if m["model"] == "choose_fewer_proof_tokens"
            ]

            all_rows.append(_format_summary_row(view_label, internal, arm_label, with_greedy))
            learned_row = _format_summary_row(view_label, internal, arm_label, learned)
            learned_rows.append(learned_row)

            by_name = {m["model"]: m for m in learned}
            et = by_name["prob_extra_trees"]
            rf = by_name["prob_random_forest"]
            et_rf_rows.append(
                {
                    "View": view_label,
                    "Internal": internal,
                    "Arm": arm_label,
                    "Features": int(rf["features"]),
                    "ET_Acc": float(et["pairwise_choice_accuracy"]),
                    "ET_AUC": float(et["auc"]),
                    "ET_Cost": float(et["mean_selected_cost"]),
                    "ET_Reg": float(et["regret_reduction_vs_random"]),
                    "RF_Acc": float(rf["pairwise_choice_accuracy"]),
                    "RF_AUC": float(rf["auc"]),
                    "RF_Cost": float(rf["mean_selected_cost"]),
                    "RF_Reg": float(rf["regret_reduction_vs_random"]),
                }
            )
            print(
                f"{arm_label:5s} | {view_label:26s} | "
                f"BestReg={learned_row['Best by Reg.']:10s} "
                f"AUC={learned_row['AUC']:.3f} Reg={learned_row['Reg.']:.3f} Cost={learned_row['Cost']:.2f} | "
                f"BestAUC={learned_row['Best by AUC']:10s} ({learned_row['Best AUC']:.3f})",
                flush=True,
            )

    summary_fields = [
        "View",
        "Internal",
        "Arm",
        "Best by Reg.",
        "Features",
        "Acc",
        "AUC",
        "Cost",
        "Reg.",
        "Best by AUC",
        "Best AUC",
        "AUC-model Reg.",
    ]
    et_fields = [
        "View",
        "Internal",
        "Arm",
        "Features",
        "ET_Acc",
        "ET_AUC",
        "ET_Cost",
        "ET_Reg",
        "RF_Acc",
        "RF_AUC",
        "RF_Cost",
        "RF_Reg",
    ]

    if args.verify:
        frozen_path = args.out_dir / "feature_view_unified_line_edit_learned_only_summary.csv"
        with frozen_path.open(newline="", encoding="utf-8") as fh:
            frozen = {(r["Arm"], r["Internal"]): r for r in csv.DictReader(fh)}
        for row in learned_rows:
            exp = frozen[(row["Arm"], row["Internal"])]
            for col in ("AUC", "Reg.", "Acc", "Cost"):
                diff = abs(float(row[col]) - float(exp[col]))
                if diff > 1e-6:
                    raise SystemExit(
                        f"Mismatch on {row['Arm']}/{row['Internal']} {col}: "
                        f"got {row[col]}, expected {exp[col]}"
                    )
        print("OK: all 10 feature-view learned-only rows match frozen CSV.", flush=True)
        return

    _write_csv(args.out_dir / "feature_view_unified_line_edit_summary.csv", summary_fields, all_rows)
    _write_csv(
        args.out_dir / "feature_view_unified_line_edit_learned_only_summary.csv",
        summary_fields,
        learned_rows,
    )
    _write_csv(
        args.out_dir / "feature_view_unified_line_edit_extratrees_summary.csv",
        et_fields,
        et_rf_rows,
    )
    print(f"Wrote updated feature-view summaries to {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
