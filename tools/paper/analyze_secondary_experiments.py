#!/usr/bin/env python3
"""Analyze ProofGAUGE secondary experiments (Fig. 5 & Fig. 8) on full_v1."""
from __future__ import annotations

import argparse
import csv
import json
import math
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
sys.path.insert(0, str(REPO / "tools/paper"))

import endpoint_model_comparison as emc


def _read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _verus_trial_map(repair_results_path: Path) -> dict[tuple[str, str, str], dict[str, Any]]:
    data = _read_json(repair_results_path)
    out: dict[tuple[str, str, str], dict[str, Any]] = {}
    for rec in data.get("results", []):
        res = rec.get("result") or {}
        audit = res.get("consistency_audit") or {}
        ok = bool(res.get("verified")) and bool(audit.get("passed"))
        ple = res.get("proof_diff_lines")
        if ple is None:
            ple = res.get("proof_adaptation_changed_lines")
        if res.get("pre_repair_success"):
            ple = 0.0
            tok = 0.0
            sec = 0.0
        else:
            tok = res.get("total_tokens")
            sec = res.get("agent_elapsed_seconds")
        out[(str(rec["pair_id"]), str(rec["event_id"]), str(rec["variant"]).upper())] = {
            "ok": ok,
            "ple": float(ple) if ple is not None else None,
            "tokens": float(tok) if tok is not None else None,
            "seconds": float(sec) if sec is not None else None,
        }
    return out


def _rocq_trial_map(pair_labels_path: Path) -> dict[tuple[str, str, str], dict[str, Any]]:
    data = _read_json(pair_labels_path)
    out: dict[tuple[str, str, str], dict[str, Any]] = {}
    for row in data.get("trial_rows", []):
        ok = bool(row.get("consistent_verified"))
        pre = bool(row.get("pre_repair_success"))
        ple = 0.0 if pre else row.get("proof_adaptation_lines")
        tok = 0.0 if pre else row.get("agent_tokens_used")
        sec = 0.0 if pre else row.get("agent_elapsed_seconds")
        side = "A" if str(row.get("variant_id")) == "agent_sample_01" else "B"
        out[(str(row["task_id"]), str(row["event_id"]), side)] = {
            "ok": ok,
            "ple": float(ple) if ple is not None else None,
            "tokens": float(tok) if tok is not None else None,
            "seconds": float(sec) if sec is not None else None,
        }
    return out


def analyze_repeated_repair(full_v1_dir: Path, secondary_dir: Path, out_dir: Path) -> dict[str, Any]:
    rep_root = secondary_dir / "repeated_repair"
    manifest = _read_json(rep_root / "selected_large_gap_pairs.json")

    base_verus = _verus_trial_map(full_v1_dir / "verus/repairs/repair_results.json")
    base_rocq = _rocq_trial_map(full_v1_dir / "rocq/analysis/pair_labels.json")

    summary: dict[str, Any] = {"arms": {}}
    for arm in ("verus", "rocq"):
        pairs = manifest[arm]
        base_map = base_verus if arm == "verus" else base_rocq
        rep_maps = []
        for rep in range(1, 5):
            rdir = rep_root / arm / f"repeat_{rep:02d}"
            if arm == "verus":
                p = rdir / "repairs/repair_results.json"
                if p.is_file():
                    rep_maps.append(_verus_trial_map(p))
            else:
                p = rdir / "analysis/pair_labels.json"
                if p.is_file():
                    rep_maps.append(_rocq_trial_map(p))

        arm_metrics: dict[str, Any] = {"pairs": len(pairs), "repeats_found": len(rep_maps), "metrics": {}}
        for metric in ("ple", "seconds", "tokens"):
            agreements = 0
            comparisons = 0
            rr_agreements = 0
            rr_comparisons = 0
            cvs: list[float] = []
            for row in pairs:
                key_id = str(row["pair_id"]) if arm == "verus" else str(row["task"])
                ev_id = str(row["event_id"])
                ba = base_map.get((key_id, ev_id, "A"))
                bb = base_map.get((key_id, ev_id, "B"))
                if not (ba and bb and ba["ok"] and bb["ok"]):
                    continue
                bva, bvb = ba[metric], bb[metric]
                if bva is None or bvb is None:
                    continue
                base_a_better = None if bva == bvb else (bva < bvb)

                side_vals = {"A": [bva], "B": [bvb]}
                rep_signs: list[int] = []
                for rm in rep_maps:
                    ra = rm.get((key_id, ev_id, "A"))
                    rb = rm.get((key_id, ev_id, "B"))
                    if ra and ra["ok"] and ra[metric] is not None:
                        side_vals["A"].append(ra[metric])
                    if rb and rb["ok"] and rb[metric] is not None:
                        side_vals["B"].append(rb[metric])
                    if ra and rb and ra["ok"] and rb["ok"]:
                        va, vb = ra[metric], rb[metric]
                        if va is not None and vb is not None and va != vb:
                            sign = 1 if va < vb else -1
                            rep_signs.append(sign)
                            if base_a_better is not None:
                                comparisons += 1
                                if (va < vb) == base_a_better:
                                    agreements += 1

                for i in range(len(rep_signs)):
                    for j in range(i + 1, len(rep_signs)):
                        rr_comparisons += 1
                        if rep_signs[i] == rep_signs[j]:
                            rr_agreements += 1

                for side in ("A", "B"):
                    vals = side_vals[side]
                    if len(vals) >= 3:
                        mu = statistics.mean(vals)
                        if mu > 0:
                            cvs.append(statistics.pstdev(vals) / mu)

            arm_metrics["metrics"][metric] = {
                "winner_agreement": (agreements / comparisons) if comparisons else None,
                "agreements": agreements,
                "non_tied_rerun_comparisons": comparisons,
                "rerun_vs_rerun_agreement": (rr_agreements / rr_comparisons) if rr_comparisons else None,
                "rerun_vs_rerun_agreements": rr_agreements,
                "rerun_vs_rerun_comparisons": rr_comparisons,
                "median_cv": statistics.median(cvs) if cvs else None,
                "cv_instances": len(cvs),
            }
        summary["arms"][arm] = arm_metrics

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "repeated_repair_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def _heldout_reference_predictions(seed: int = 20260627) -> dict[str, dict[tuple[str, str], list[float]]]:
    """Recompute exact 10x5 held-out reference selector scores from frozen full_v1 features."""
    ep = [e for e in emc.ENDPOINTS if e.name == "proof_local_edits"][0]
    suite = {m.name: m for m in emc.model_suite(seed)}
    configs = (
        ("verus", "full_atomic_v2", "prob_random_forest"),
        ("rocq", "size_and_layout", "prob_logistic_l2"),
    )
    out: dict[str, dict[tuple[str, str], list[float]]] = {}
    for arm, view, model_name in configs:
        ds = _read_json(REPO / f"data/frozen/paper-results/features/features_{arm}.json")
        rows = []
        for r in ds["rows"]:
            rr = dict(r)
            rr["endpoint_cost_a"] = float(r["label_score_a"])
            rr["endpoint_cost_b"] = float(r["label_score_b"])
            rr["proof_tokens_a"] = 0.0
            rr["proof_tokens_b"] = 0.0
            rows.append(rr)
        res = emc.evaluate_endpoint(
            arm=arm,
            endpoint=ep,
            dataset=ds,
            rows=rows,
            view=view,
            models=[suite[model_name]],
            repeats=10,
            folds=5,
            seed=seed,
        )
        by_key: dict[tuple[str, str], list[float]] = defaultdict(list)
        for p in res["predictions"]:
            if p["model"] == model_name:
                by_key[(str(p["task"]), str(p["event_id"]))].append(float(p["score"]))
        out[arm] = by_key
    return out


def analyze_agent_sensitivity(
    secondary_dir: Path,
    out_dir: Path,
    *,
    only_runners: list[str] | None = None,
) -> dict[str, Any]:
    sens_root = secondary_dir / "agent_sensitivity"
    order = _read_json(sens_root / "sensitivity_order.json")
    ref_preds = _heldout_reference_predictions(seed=20260627)

    runners = sorted(p.name for p in sens_root.iterdir() if p.is_dir())
    if only_runners:
        allowed = set(only_runners)
        runners = [r for r in runners if r in allowed]
    summary: dict[str, Any] = {"runners": {}}
    for runner in runners:
        r_res: dict[str, Any] = {}
        for arm in ("verus", "rocq"):
            arm_dir = sens_root / runner / arm
            if not arm_dir.is_dir():
                continue
            if arm == "verus":
                p = arm_dir / "repairs/repair_results.json"
                if not p.is_file():
                    continue
                tmap = _verus_trial_map(p)
            else:
                p = arm_dir / "analysis/pair_labels.json"
                if not p.is_file():
                    continue
                tmap = _rocq_trial_map(p)

            audited_pairs = 0
            non_tied = 0
            agree = 0
            rep_acc: list[list[int]] = [[] for _ in range(10)]
            rep_rand = [0.0] * 10
            rep_orac = [0.0] * 10
            rep_sel = [0.0] * 10

            for item in order[arm]:
                key_id = str(item["pair_id"]) if arm == "verus" else str(item["task"])
                ev_id = str(item["event_id"])
                ta = tmap.get((key_id, ev_id, "A"))
                tb = tmap.get((key_id, ev_id, "B"))
                if not (ta and tb and ta["ok"] and tb["ok"] and ta["ple"] is not None and tb["ple"] is not None):
                    continue
                audited_pairs += 1
                ca, cb = ta["ple"], tb["ple"]
                scores = ref_preds[arm].get((str(item["task"]), ev_id), [])
                if len(scores) == 10:
                    for rep_idx, sc in enumerate(scores):
                        rep_rand[rep_idx] += (ca + cb) / 2.0
                        rep_orac[rep_idx] += min(ca, cb)
                        choose_a = sc >= 0.5
                        rep_sel[rep_idx] += ca if choose_a else cb
                        if ca != cb:
                            rep_acc[rep_idx].append(int(choose_a == (ca < cb)))
                if ca != cb:
                    non_tied += 1
                    alt_a_better = 1 if ca < cb else 0
                    if alt_a_better == int(item["main_label_a_better"]):
                        agree += 1

            accs = [sum(v) / len(v) for v in rep_acc if v]
            recs = [
                (rep_rand[i] - rep_sel[i]) / (rep_rand[i] - rep_orac[i])
                for i in range(10)
                if (rep_rand[i] - rep_orac[i]) > 0
            ]
            r_res[arm] = {
                "audited_pairs": audited_pairs,
                "non_tied_pairs": non_tied,
                "direction_agreement": (agree / non_tied) if non_tied else None,
                "selector_accuracy": float(np.mean(accs)) if accs else None,
                "regret_recovery": float(np.mean(recs)) if recs else None,
            }
        summary["runners"][runner] = r_res

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "agent_sensitivity_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["repeated-repair", "agent-sensitivity", "both"], default="both")
    parser.add_argument("--full-v1-dir", type=Path, required=True)
    parser.add_argument("--secondary-dir", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--runners", nargs="*", default=None, help="Optional subset of runner directories to include.")
    args = parser.parse_args()
    if args.mode in ("repeated-repair", "both"):
        res = analyze_repeated_repair(args.full_v1_dir, args.secondary_dir, args.output_dir)
        print("=== REPEATED REPAIR ===")
        print(json.dumps(res, indent=2))
    if args.mode in ("agent-sensitivity", "both"):
        res = analyze_agent_sensitivity(args.secondary_dir, args.output_dir, only_runners=args.runners)
        print("=== AGENT SENSITIVITY ===")
        print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
