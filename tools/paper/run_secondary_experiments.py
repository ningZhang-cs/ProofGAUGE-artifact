#!/usr/bin/env python3
"""Unified secondary-experiment runner for ProofGAUGE (full_v1).

Supports two fully resumable experiments on top of an existing `full_v1` run:

1. `repeated-repair` (Figure 5 — Repeated-Repair Stability):
   Selects the top-K (default 32) largest-gap distinct-task primary pairs per
   ecosystem and runs R (default 4) additional independent repair passes per
   side using the main repair setting (`codex-cli` + `gpt-6.1-terra`, high
   effort, 300s strict budget).

2. `agent-sensitivity` (Figure 8 — Repair-Agent / Cross-Model Sensitivity):
   Builds a single permanent, deterministic, project- and event-family-balanced
   ordering (`sensitivity_order.json`) over all 485 Verus + 678 Rocq primary
   comparisons. Running with `--limit 150` executes indices [0..149]; expanding
   later to `--limit 250` automatically resumes [0..149] from disk and executes
   only the 100 new pairs [150..249].
"""
from __future__ import annotations

import argparse
import json
import random
import shutil
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
sys.path.insert(0, str(REPO / "engines/verus/src"))
sys.path.insert(0, str(REPO / "engines/rocq/src"))

from proofgauge_rocq.analysis.rq2_labels import LabelAnalysisConfig, RocqRQ2LabelAnalyzer
from proofgauge_rocq.core.json_io import read_json, write_json
from proofgauge_rocq.core.models import PipelineConfig
from proofgauge_rocq.pipelines.rq2_events import RQ2EventRepairPipeline
from proofgauge_verus.analysis.maintenance_events import (
    MaintenanceEventRepairConfig,
    MaintenanceEventRepairRunner,
)
from proofgauge_verus.analysis.repair_features import build_repair_dataset


def _round_robin_stratified(rows: list[dict[str, Any]], *, arm: str, seed: int) -> list[dict[str, Any]]:
    """Deterministic ordering balanced across (project, event_type), prioritizing distinct tasks first."""
    rng = random.Random(seed)
    by_task: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        by_task[str(row["task"])].append(row)
    for task_rows in by_task.values():
        task_rows.sort(key=lambda r: (str(r["event_type"]), str(r["event_id"]), str(r["pair_id"])))
        rng.shuffle(task_rows)

    def _project(task: str) -> str:
        return task.split("__")[0]

    # Round 0 takes 1st event from each task, Round 1 takes 2nd, etc., balanced by (project, event_type).
    ordered: list[dict[str, Any]] = []
    max_rounds = max((len(v) for v in by_task.values()), default=0)
    for rnd in range(max_rounds):
        buckets: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
        for task in sorted(by_task):
            if rnd < len(by_task[task]):
                r = by_task[task][rnd]
                buckets[(_project(task), str(r["event_type"]))].append(r)
        keys = sorted(buckets)
        rng.shuffle(keys)
        for k in keys:
            rng.shuffle(buckets[k])
        active = True
        while active:
            active = False
            for k in keys:
                if buckets[k]:
                    ordered.append(buckets[k].pop(0))
                    active = True
    assert len(ordered) == len(rows)
    return ordered


def _select_top_large_gap_pairs(rows: list[dict[str, Any]], count: int) -> list[dict[str, Any]]:
    """Pick `count` largest-gap primary pairs, preferring distinct tasks first."""
    ranked = sorted(
        rows,
        key=lambda r: (
            -float(r.get("label_score_gap") or 0.0),
            -float(r.get("relative_label_gap") or 0.0),
            str(r["task"]),
            str(r["event_id"]),
            str(r["pair_id"]),
        ),
    )
    selected: list[dict[str, Any]] = []
    seen_tasks: set[str] = set()
    leftovers: list[dict[str, Any]] = []
    for r in ranked:
        t = str(r["task"])
        if t not in seen_tasks:
            seen_tasks.add(t)
            selected.append(r)
            if len(selected) >= count:
                return selected
        else:
            leftovers.append(r)
    for r in leftovers:
        selected.append(r)
        if len(selected) >= count:
            break
    return selected


def _load_or_create_sensitivity_order(full_v1_dir: Path, out_root: Path, seed: int = 20261214) -> dict[str, list[dict[str, Any]]]:
    order_path = out_root / "sensitivity_order.json"
    if order_path.is_file():
        return json.loads(order_path.read_text(encoding="utf-8"))
    verus_rows = json.loads((full_v1_dir / "verus/analysis/primary_comparisons.json").read_text(encoding="utf-8"))["rows"]
    rocq_rows = json.loads((full_v1_dir / "rocq/analysis/primary_comparisons.json").read_text(encoding="utf-8"))["rows"]
    order = {
        "verus": [
            {
                "rank": idx,
                "task": r["task"],
                "pair_id": r["pair_id"],
                "event_id": r["event_id"],
                "event_type": r["event_type"],
                "main_label_a_better": int(r["label_a_better"]),
                "main_score_a": float(r["label_score_a"]),
                "main_score_b": float(r["label_score_b"]),
            }
            for idx, r in enumerate(_round_robin_stratified(verus_rows, arm="verus", seed=seed))
        ],
        "rocq": [
            {
                "rank": idx,
                "task": r["task"],
                "pair_id": r["pair_id"],
                "event_id": r["event_id"],
                "event_type": r["event_type"],
                "main_label_a_better": int(r["label_a_better"]),
                "main_score_a": float(r["label_score_a"]),
                "main_score_b": float(r["label_score_b"]),
            }
            for idx, r in enumerate(_round_robin_stratified(rocq_rows, arm="rocq", seed=seed + 1))
        ],
    }
    order_path.parent.mkdir(parents=True, exist_ok=True)
    order_path.write_text(json.dumps(order, indent=2) + "\n", encoding="utf-8")
    print(f"[Manifest] Saved deterministic sensitivity_order.json (verus={len(order['verus'])}, rocq={len(order['rocq'])})", flush=True)
    return order


def _run_verus_subset(
    *,
    full_v1_dir: Path,
    selected_rows: list[dict[str, Any]],
    output_dir: Path,
    agent_type: str,
    model: str,
    reasoning_effort: str,
    timeout_seconds: int,
    verus_timeout: int,
    parallel: int,
    verus_path: str,
) -> dict[str, Any]:
    verus_src = full_v1_dir / "verus"
    all_pairs = json.loads((verus_src / "pairs_selected/pairs.json").read_text(encoding="utf-8"))["pairs"]
    all_events = json.loads((verus_src / "events_selected/repair_event_index.json").read_text(encoding="utf-8"))["events"]

    pair_by_id = {p["pair_id"]: p for p in all_pairs}
    event_by_key = {(e["task"], e["event_id"]): e for e in all_events}

    sel_pair_ids = {r["pair_id"] for r in selected_rows}
    sel_event_keys = {(r["task"], r["event_id"]) for r in selected_rows}

    sub_pairs_dir = output_dir / "inputs/pairs"
    sub_events_dir = output_dir / "inputs/events"
    sub_pairs_dir.mkdir(parents=True, exist_ok=True)
    (sub_events_dir / "events").mkdir(parents=True, exist_ok=True)

    sel_pairs = [pair_by_id[pid] for pid in sorted(sel_pair_ids)]
    (sub_pairs_dir / "pairs.json").write_text(json.dumps({"pairs": sel_pairs}, indent=2) + "\n", encoding="utf-8")

    # Sync only the selected event directories (preserving existing symlinks/dirs cleanly)
    wanted_names: set[str] = set()
    sel_events: list[dict[str, Any]] = []
    for task, ev_id in sorted(sel_event_keys):
        rec = event_by_key[(task, ev_id)]
        src_dir = Path(rec["event_dir"])
        dst_dir = sub_events_dir / "events" / src_dir.name
        wanted_names.add(src_dir.name)
        if not dst_dir.exists():
            shutil.copytree(src_dir, dst_dir)
        sel_events.append({**rec, "event_dir": str(dst_dir.resolve())})
    # Remove any stale event dir not in wanted_names
    for existing in (sub_events_dir / "events").iterdir():
        if existing.name not in wanted_names:
            shutil.rmtree(existing)
    (sub_events_dir / "repair_event_index.json").write_text(
        json.dumps({"events": sel_events}, indent=2) + "\n", encoding="utf-8"
    )

    repairs_dir = output_dir / "repairs"
    print(
        f"[Verus] Running {len(selected_rows)} pairs ({len(selected_rows) * 2} trials) -> {repairs_dir} "
        f"(agent={agent_type}, model={model}, effort={reasoning_effort}, parallel={parallel})",
        flush=True,
    )
    verus_project_root = REPO / "engines/verus"
    summary = MaintenanceEventRepairRunner(verus_project_root).run(
        MaintenanceEventRepairConfig(
            pairs_dir=sub_pairs_dir,
            events_dir=sub_events_dir,
            output_dir=repairs_dir,
            agent_type=agent_type,
            model=model,
            reasoning_effort=reasoning_effort,
            verus_path=verus_path,
            task_timeout_seconds=timeout_seconds,
            verus_timeout_seconds=verus_timeout,
            parallel=parallel,
            expose_oracle=False,
            overwrite=False,
        )
    )
    analysis_dir = output_dir / "analysis"
    analysis_dir.mkdir(parents=True, exist_ok=True)
    ds = build_repair_dataset(
        repairs_dir / "repair_results.json",
        sub_pairs_dir / "pairs.json",
        label_strategy="proof_adaptation_lines",
    )
    (analysis_dir / "primary_comparisons.json").write_text(
        json.dumps({"audit": ds.audit, "feature_names": ds.feature_names, "rows": ds.rows}, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"[Verus DONE] {output_dir}: {summary} | primary_non_tie={len(ds.rows)}", flush=True)
    return summary


def _run_rocq_subset(
    *,
    full_v1_dir: Path,
    selected_rows: list[dict[str, Any]],
    output_dir: Path,
    agent_type: str,
    model: str,
    reasoning_effort: str,
    timeout_seconds: int,
    parallel: int,
) -> dict[str, Any]:
    rocq_src_cfg_path = full_v1_dir / "rocq/events/rq2_event_config.json"
    raw_cfg = read_json(rocq_src_cfg_path)
    base_dir = rocq_src_cfg_path.parent

    sel_event_ids = {r["event_id"] for r in selected_rows}
    sel_tasks = {r["task"] for r in selected_rows}

    # Resolve all relative paths against base_dir so the subset config works from any output_dir
    def _abs(p: str | None) -> str | None:
        if not p:
            return p
        path = Path(p)
        return str(path if path.is_absolute() else (base_dir / path).resolve())

    sub_variants = []
    for v in raw_cfg["variants"]:
        if v["task_id"] in sel_tasks:
            nv = dict(v)
            nv["path"] = _abs(v.get("path"))
            sub_variants.append(nv)

    sub_events = []
    for e in raw_cfg["events"]:
        if e["event_id"] in sel_event_ids:
            ne = dict(e)
            edit = dict(e.get("edit") or {})
            if edit.get("changed_task_path"):
                edit["changed_task_path"] = _abs(edit["changed_task_path"])
            ne["edit"] = edit
            sub_events.append(ne)

    sub_projects = []
    for pr in raw_cfg.get("projects", []):
        npr = dict(pr)
        if npr.get("root"):
            npr["root"] = _abs(npr["root"])
        sub_projects.append(npr)

    sub_project = dict(raw_cfg.get("project") or {})
    if sub_project.get("root"):
        sub_project["root"] = _abs(sub_project["root"])

    rocq_agent_type = "agy" if agent_type in {"agy", "agy_cli", "agy-cli"} else "codex"
    rocq_strategy = "agy_cli" if rocq_agent_type == "agy" else "codex_cli"
    sub_cfg = {
        "dataset_id": f"{raw_cfg['dataset_id']}__subset_{len(sub_events)}",
        "repair_strategy": rocq_strategy,
        "agent": {
            "type": rocq_agent_type,
            "profile": None,
            "model": model,
            "sandbox": "workspace-write",
            "approval": "never",
            "timeout_seconds": timeout_seconds,
            "reasoning_effort": reasoning_effort,
        },
        "project": sub_project,
        "projects": sub_projects,
        "variants": sub_variants,
        "events": sub_events,
    }
    sub_cfg_path = output_dir / "inputs/rq2_event_config.json"
    sub_cfg_path.parent.mkdir(parents=True, exist_ok=True)
    write_json(sub_cfg_path, sub_cfg)

    repairs_dir = output_dir / "repairs"
    print(
        f"[Rocq] Running {len(sub_events)} pairs ({len(sub_events) * 2} trials) -> {repairs_dir} "
        f"(agent={rocq_agent_type}, model={model}, effort={reasoning_effort}, parallel={parallel})",
        flush=True,
    )
    ev_cfg_obj = PipelineConfig.from_dict(sub_cfg, base_dir=sub_cfg_path.parent)
    results = RQ2EventRepairPipeline(ev_cfg_obj).run(repairs_dir, max_workers=parallel)

    analysis_dir = output_dir / "analysis"
    analysis_dir.mkdir(parents=True, exist_ok=True)
    analysis = RocqRQ2LabelAnalyzer().analyze(
        LabelAnalysisConfig(
            config_path=sub_cfg_path,
            repair_results_path=repairs_dir / "repair_results.json",
            output_dir=analysis_dir,
            tag="secondary",
        )
    )
    write_json(analysis_dir / "pair_labels.json", analysis)
    strict_rows = analysis["strategies"]["survival_aware_proof_adaptation"]["strict_rows"]
    primary_rows = [
        {**row, "task": row["task_id"], "pair_id": f"{row['task_id']}__{row['variant_a']}__{row['variant_b']}"}
        for row in strict_rows
    ]
    write_json(
        analysis_dir / "primary_comparisons.json",
        {
            "dataset_id": ev_cfg_obj.dataset_id,
            "summary": analysis["strategies"]["survival_aware_proof_adaptation"]["summary"],
            "rows": primary_rows,
        },
    )
    print(f"[Rocq DONE] {output_dir}: trials={len(results)} | strict_non_tie={len(primary_rows)}", flush=True)
    return {"trials": len(results), "strict_non_tie": len(primary_rows)}


def main() -> None:
    parser = argparse.ArgumentParser(description="Run ProofGAUGE secondary experiments (Fig. 5 & Fig. 8).")
    parser.add_argument("--experiment", choices=["repeated-repair", "agent-sensitivity"], required=True)
    parser.add_argument("--arm", choices=["verus", "rocq", "both"], default="both")
    parser.add_argument("--full-v1-dir", type=Path, required=True)
    parser.add_argument("--output-root", type=Path, required=True)
    parser.add_argument("--runner-label", default="codex-gpt-6.1-terra-high")
    parser.add_argument("--agent-type", default="codex-cli", choices=["codex-cli", "agy-cli"])
    parser.add_argument("--model", default="gpt-6.1-terra")
    parser.add_argument("--reasoning-effort", default="high")
    parser.add_argument("--limit", type=int, default=150, help="Pairs per arm for agent-sensitivity (resumable prefix).")
    parser.add_argument("--count", type=int, default=32, help="Large-gap pairs per arm for repeated-repair.")
    parser.add_argument("--repeats", type=int, default=4, help="Additional independent repair passes for repeated-repair.")
    parser.add_argument("--timeout-seconds", type=int, default=300)
    parser.add_argument("--verus-timeout", type=int, default=90)
    parser.add_argument("--verus-path", default="verus")
    parser.add_argument("--parallel-verus", type=int, default=12)
    parser.add_argument("--parallel-rocq", type=int, default=8)
    parser.add_argument("--seed", type=int, default=20261214)
    args = parser.parse_args()

    arms = ["verus", "rocq"] if args.arm == "both" else [args.arm]

    if args.experiment == "repeated-repair":
        exp_root = args.output_root / "repeated_repair"
        exp_root.mkdir(parents=True, exist_ok=True)
        manifest_path = exp_root / "selected_large_gap_pairs.json"
        if manifest_path.is_file():
            selected_by_arm = json.loads(manifest_path.read_text(encoding="utf-8"))
        else:
            v_rows = json.loads((args.full_v1_dir / "verus/analysis/primary_comparisons.json").read_text(encoding="utf-8"))["rows"]
            r_rows = json.loads((args.full_v1_dir / "rocq/analysis/primary_comparisons.json").read_text(encoding="utf-8"))["rows"]
            selected_by_arm = {
                "verus": [
                    {k: r[k] for k in ("task", "pair_id", "event_id", "event_type", "label_a_better", "label_score_a", "label_score_b", "label_score_gap", "relative_label_gap")}
                    for r in _select_top_large_gap_pairs(v_rows, args.count)
                ],
                "rocq": [
                    {k: r[k] for k in ("task", "pair_id", "event_id", "event_type", "label_a_better", "label_score_a", "label_score_b", "label_score_gap", "relative_label_gap")}
                    for r in _select_top_large_gap_pairs(r_rows, args.count)
                ],
            }
            manifest_path.write_text(json.dumps(selected_by_arm, indent=2) + "\n", encoding="utf-8")

        for arm in arms:
            sel = selected_by_arm[arm][: args.count]
            for rep in range(1, args.repeats + 1):
                rep_dir = exp_root / arm / f"repeat_{rep:02d}"
                if arm == "verus":
                    _run_verus_subset(
                        full_v1_dir=args.full_v1_dir,
                        selected_rows=sel,
                        output_dir=rep_dir,
                        agent_type=args.agent_type,
                        model=args.model,
                        reasoning_effort=args.reasoning_effort,
                        timeout_seconds=args.timeout_seconds,
                        verus_timeout=args.verus_timeout,
                        parallel=args.parallel_verus,
                        verus_path=args.verus_path,
                    )
                else:
                    _run_rocq_subset(
                        full_v1_dir=args.full_v1_dir,
                        selected_rows=sel,
                        output_dir=rep_dir,
                        agent_type=args.agent_type,
                        model=args.model,
                        reasoning_effort=args.reasoning_effort,
                        timeout_seconds=args.timeout_seconds,
                        parallel=args.parallel_rocq,
                    )
        return

    # agent-sensitivity
    exp_root = args.output_root / "agent_sensitivity"
    order = _load_or_create_sensitivity_order(args.full_v1_dir, exp_root, seed=args.seed)
    for arm in arms:
        sel = order[arm][: args.limit]
        run_dir = exp_root / args.runner_label / arm
        if arm == "verus":
            _run_verus_subset(
                full_v1_dir=args.full_v1_dir,
                selected_rows=sel,
                output_dir=run_dir,
                agent_type=args.agent_type,
                model=args.model,
                reasoning_effort=args.reasoning_effort,
                timeout_seconds=args.timeout_seconds,
                verus_timeout=args.verus_timeout,
                parallel=args.parallel_verus,
                verus_path=args.verus_path,
            )
        else:
            _run_rocq_subset(
                full_v1_dir=args.full_v1_dir,
                selected_rows=sel,
                output_dir=run_dir,
                agent_type=args.agent_type,
                model=args.model,
                reasoning_effort=args.reasoning_effort,
                timeout_seconds=args.timeout_seconds,
                parallel=args.parallel_rocq,
            )


if __name__ == "__main__":
    main()
