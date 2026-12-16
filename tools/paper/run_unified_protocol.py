#!/usr/bin/env python3
"""Unified symmetric ProofGAUGE benchmark runner for both Verus and Rocq.

Enforces 1:1 protocol parity across ecosystems:
- Single model & budget: Codex CLI (`--json`) + `gpt-6.1-terra` (`reasoning_effort=high`), 300s/trial
- Clean baseline workspaces (no extra skills/docs in either ecosystem)
- Round-robin project-balanced task sampling (fixed seed)
- Stage 1: wave-based sampling (`samples=2`, `candidate_budget=4`), 1 distinct pair `(A, B)` per task
- Stage 2: `events_per_task=4` (1 per paper category) + 1 completion round + offline oracle + pre_repair_check
- Stage 3: strict 300s budget + `pre_repair_success` short-circuit (0 edits / 0 tokens / 0 seconds)
- Full checkpoint & resume at every stage
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
sys.path.insert(0, str(REPO / "engines/verus/src"))
sys.path.insert(0, str(REPO / "engines/rocq/src"))
sys.path.insert(0, str(REPO / "engines/rocq/scripts"))

PAPER_CHANGE_TYPES = (
    "contract-evolution",
    "exec-behavior-evolution",
    "boundary-case-support",
    "representation-refactoring",
)


def round_robin_by_group(items: list[dict[str, Any]], group_key: str, *, seed: int) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    buckets: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for item in items:
        buckets[str(item[group_key])].append(item)
    groups = sorted(buckets.keys())
    for g in groups:
        rng.shuffle(buckets[g])
    rng.shuffle(groups)
    ordered: list[dict[str, Any]] = []
    idx = 0
    while True:
        added = False
        for g in groups:
            if idx < len(buckets[g]):
                ordered.append(buckets[g][idx])
                added = True
        if not added:
            break
        idx += 1
    return ordered


def _token_set(text: str) -> set[str]:
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", text))


def _pick_most_distinct_pair(variants: list[dict[str, Any]], text_fn) -> tuple[dict[str, Any], dict[str, Any]]:
    """Deterministically pick the 2 most structurally distinct verified variants."""
    best_pair = (variants[0], variants[1])
    best_score = -1.0
    for i in range(len(variants)):
        ti = text_fn(variants[i])
        toks_i = _token_set(ti)
        lines_i = len(ti.splitlines())
        for j in range(i + 1, len(variants)):
            tj = text_fn(variants[j])
            toks_j = _token_set(tj)
            lines_j = len(tj.splitlines())
            union = len(toks_i | toks_j)
            jaccard_dist = 1.0 - (len(toks_i & toks_j) / union) if union else 0.0
            line_gap = abs(lines_i - lines_j) / max(lines_i, lines_j, 1)
            score = jaccard_dist + 0.25 * line_gap
            if score > best_score:
                best_score = score
                best_pair = (variants[i], variants[j])
    return best_pair


# =============================================================================
# VERUS UNIFIED PIPELINE
# =============================================================================

def _verus_attempt_record(
    *,
    task_id: str,
    task_path: Path,
    attempt_idx: int,
    samples_root: Path,
    verus_project_root: Path,
    verus_path: str,
    model: str,
    reasoning_effort: str,
    timeout: int,
    verus_timeout: int,
) -> dict[str, Any]:
    from proofgauge_verus.agents.codex_cli import CodexCliAgent
    from proofgauge_verus.analysis.experiment_audit import ProofEscapeAuditor
    from proofgauge_verus.analysis.maintainability_metrics import count_maintainability_metrics
    from proofgauge_verus.analysis.repair_features import _normalized_proof_hash
    from proofgauge_verus.analysis.spec_checker import SpecPreservationChecker
    from proofgauge_verus.analysis.verus_runner import VerusRunner
    from proofgauge_verus.extractors.verification import VerificationExtractor
    from proofgauge_verus.runner.task_runner import TaskRunner
    from proofgauge_verus.runner.workspace import WorkspaceManager

    attempt_dir = samples_root / f"{task_id}__sample_{attempt_idx:02d}"
    meta_path = attempt_dir / "attempt_record.json"
    final_copy = attempt_dir / "final.rs"
    if meta_path.is_file():
        return json.loads(meta_path.read_text(encoding="utf-8"))

    attempt_dir.mkdir(parents=True, exist_ok=True)
    agent = CodexCliAgent(model=model, reasoning_effort=reasoning_effort)
    runner = VerusRunner(verus_path=verus_path, timeout=verus_timeout)
    extractor = VerificationExtractor(runner)
    workspace_mgr = WorkspaceManager(verus_project_root)
    task_runner = TaskRunner(
        agent=agent,
        extractor=extractor,
        workspace_manager=workspace_mgr,
        verus_path=verus_path,
    )
    result = task_runner.run(
        task_file=task_path,
        output_dir=attempt_dir,
        skills_config="none",
        task_timeout=timeout,
    )
    # TaskRunner writes the post-run snapshot to <task_stem>.final.rs
    saved_rs = attempt_dir / f"{task_path.stem}.final.rs"
    if not saved_rs.is_file():
        candidates = [p for p in attempt_dir.glob("*.rs") if p.name != "final.rs"]
        saved_rs = candidates[0] if candidates else final_copy
    base_text = task_path.read_text(encoding="utf-8")
    final_text = saved_rs.read_text(encoding="utf-8") if saved_rs.is_file() else ""
    if final_text and not final_copy.is_file():
        final_copy.write_text(final_text, encoding="utf-8")

    spec_ok = bool(final_text and SpecPreservationChecker.check(base_text, final_text).preserved)
    escape_audit = ProofEscapeAuditor().audit(
        base_text=base_text,
        candidate_text=final_text,
        candidate_label=f"{task_id}#sample_{attempt_idx:02d}",
    )
    clean_verified = bool(
        result.get("verified")
        and result.get("within_budget", True)
        and not result.get("timeout")
        and result.get("agent_exit_code", 0) == 0
        and spec_ok
        and escape_audit.passed
        and bool(final_text)
    )
    norm_hash = _normalized_proof_hash(final_text) if final_text else ""
    metrics = (
        count_maintainability_metrics(
            final_text,
            verifier={
                "verified": result.get("verified"),
                "verification_time_ms": result.get("verification_time_ms"),
                "smt_time_ms": result.get("smt_time_ms"),
                "rlimit_count": result.get("rlimit_count"),
            },
        )
        if clean_verified
        else {}
    )
    record = {
        "task": task_id,
        "variant_id": f"sample_{attempt_idx:02d}",
        "attempt": attempt_idx,
        "final_path": str(final_copy.resolve()),
        "verified": bool(result.get("verified")),
        "spec_preserved": spec_ok,
        "escape_clean": escape_audit.passed,
        "within_budget": bool(result.get("within_budget", True)),
        "clean_verified": clean_verified,
        "normalized_proof_hash": norm_hash,
        "total_time_seconds": result.get("total_time_seconds"),
        "total_tokens": result.get("total_tokens"),
        "metrics": metrics,
    }
    meta_path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return record


def run_verus_unified(args: argparse.Namespace) -> None:
    from proofgauge_verus.analysis.maintenance_events import (
        AgentMaintenanceEventGenerator,
        MaintenanceEventGenerationConfig,
        MaintenanceEventRepairConfig,
        MaintenanceEventRepairRunner,
    )
    from proofgauge_verus.analysis.repair_features import build_repair_dataset, extract_verus_proof_text
    from proofgauge_verus.analysis.verus_runner import VerusRunner

    verus_project_root = REPO / "engines/verus"
    dataset_dir = verus_project_root / "benchmarks/verusage-maintainability-full-849"
    manifest = json.loads((dataset_dir / "manifest.json").read_text(encoding="utf-8"))
    verus_path = VerusRunner(verus_path=args.verus_path).find_verus(str(verus_project_root))

    out_root = (args.output_dir / "verus").resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    stage1_dir = out_root / "stage1"
    samples_root = stage1_dir / "samples"
    samples_root.mkdir(parents=True, exist_ok=True)

    ordered_tasks = round_robin_by_group(manifest["tasks"], "project", seed=args.seed)
    stage1_target = args.stage1_target_tasks
    target_complete = args.target_tasks

    print(
        f"[Verus] Balanced pool={len(ordered_tasks)} tasks across {len({t['project'] for t in ordered_tasks})} projects | "
        f"stage1_target={stage1_target} | target_complete={target_complete} | parallel={args.parallel}",
        flush=True,
    )

    # Check TaskRunner saves workspace task.rs cleanly — let's verify in _verus_attempt_record:
    # Actually TaskRunner cleans up workspace unless we check if TaskRunner saves task.rs!
    # Wait: let's inspect TaskRunner behavior; we'll ensure TaskRunner copies final task.rs into output_dir!
    distinct_by_task: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    attempts_by_task: dict[str, list[dict[str, Any]]] = defaultdict(list)

    cursor = 0
    wave_num = 0
    while len([t for t, d in distinct_by_task.items() if len(d) >= 2]) < stage1_target and cursor < len(ordered_tasks):
        wave_num += 1
        needed = stage1_target - len([t for t, d in distinct_by_task.items() if len(d) >= 2])
        est_wave = max(12, int((needed * 1.5) + 4))
        wave_size = min(args.wave_size, est_wave, len(ordered_tasks) - cursor)
        wave_tasks = ordered_tasks[cursor : cursor + wave_size]
        cursor += wave_size

        # Initial 2 samples per wave task
        initial_jobs = [
            (t["task_id"], dataset_dir / t["benchmark_file"], s)
            for t in wave_tasks
            for s in (1, 2)
        ]
        print(f"[Verus Stage 1] Wave {wave_num}: {len(wave_tasks)} tasks ({len(initial_jobs)} initial attempts)...", flush=True)
        with ThreadPoolExecutor(max_workers=args.parallel) as ex:
            futs = {
                ex.submit(
                    _verus_attempt_record,
                    task_id=tid,
                    task_path=tpath,
                    attempt_idx=s,
                    samples_root=samples_root,
                    verus_project_root=verus_project_root,
                    verus_path=verus_path,
                    model=args.model,
                    reasoning_effort=args.reasoning_effort,
                    timeout=args.timeout_seconds,
                    verus_timeout=args.verus_timeout,
                ): (tid, s)
                for tid, tpath, s in initial_jobs
            }
            for fut in as_completed(futs):
                rec = fut.result()
                tid = rec["task"]
                attempts_by_task[tid].append(rec)
                if rec["clean_verified"] and rec["normalized_proof_hash"]:
                    distinct_by_task[tid].setdefault(rec["normalized_proof_hash"], rec)

        # Completion attempts (3..candidate_budget) for wave tasks with exactly 1 distinct verified variant
        comp_jobs = []
        for t in wave_tasks:
            tid = t["task_id"]
            if len(distinct_by_task[tid]) == 1:
                for s in range(3, args.candidate_budget + 1):
                    comp_jobs.append((tid, dataset_dir / t["benchmark_file"], s))
        if comp_jobs:
            print(f"[Verus Stage 1] Wave {wave_num} completions: {len(comp_jobs)} attempts...", flush=True)
            with ThreadPoolExecutor(max_workers=args.parallel) as ex:
                futs = {
                    ex.submit(
                        _verus_attempt_record,
                        task_id=tid,
                        task_path=tpath,
                        attempt_idx=s,
                        samples_root=samples_root,
                        verus_project_root=verus_project_root,
                        verus_path=verus_path,
                        model=args.model,
                        reasoning_effort=args.reasoning_effort,
                        timeout=args.timeout_seconds,
                        verus_timeout=args.verus_timeout,
                    ): (tid, s)
                    for tid, tpath, s in comp_jobs
                }
                for fut in as_completed(futs):
                    rec = fut.result()
                    tid = rec["task"]
                    attempts_by_task[tid].append(rec)
                    if rec["clean_verified"] and rec["normalized_proof_hash"]:
                        distinct_by_task[tid].setdefault(rec["normalized_proof_hash"], rec)

        ready_tasks = [t["task_id"] for t in ordered_tasks[:cursor] if len(distinct_by_task[t["task_id"]]) >= 2]
        print(
            f"[Verus Stage 1] After wave {wave_num}: attempted={cursor} tasks, "
            f"paired_ready={len(ready_tasks)}/{stage1_target} | "
            f"projects={dict(Counter(tid.split('__')[0] for tid in ready_tasks))}",
            flush=True,
        )

    # Select first stage1_target tasks in balanced round-robin order
    paired_task_ids = [t["task_id"] for t in ordered_tasks[:cursor] if len(distinct_by_task[t["task_id"]]) >= 2][:stage1_target]
    if not paired_task_ids:
        raise RuntimeError("Verus Stage 1 produced 0 tasks with >=2 distinct verified variants.")

    # Write Stage 1 variants.json & pairs/ (1 pair per task)
    pairs_dir = out_root / "pairs"
    pairs_dir.mkdir(parents=True, exist_ok=True)
    variants_list: list[dict[str, Any]] = []
    pair_entries: list[dict[str, Any]] = []

    for tid in paired_task_ids:
        uniq = list(distinct_by_task[tid].values())
        va, vb = _pick_most_distinct_pair(
            uniq,
            lambda rec: extract_verus_proof_text(Path(rec["final_path"]).read_text(encoding="utf-8")),
        )
        pair_hash = hashlib.sha1(f"{tid}:{va['normalized_proof_hash']}:{vb['normalized_proof_hash']}".encode()).hexdigest()[:16]
        pair_id = f"pair-{pair_hash}"
        pdir = pairs_dir / pair_id
        pdir.mkdir(parents=True, exist_ok=True)
        va_dst = pdir / "variant_a.rs"
        vb_dst = pdir / "variant_b.rs"
        shutil.copy2(va["final_path"], va_dst)
        shutil.copy2(vb["final_path"], vb_dst)
        for v_rec, dst, suffix in ((va, va_dst, "a"), (vb, vb_dst, "b")):
            variants_list.append({
                "variant_id": f"{tid}__{v_rec['variant_id']}",
                "task": tid,
                "verified": True,
                "final_path": str(dst.resolve()),
                "normalized_proof_hash": v_rec["normalized_proof_hash"],
                "total_time_seconds": v_rec["total_time_seconds"],
                "total_tokens": v_rec["total_tokens"],
            })
        pair_obj = {
            "pair_id": pair_id,
            "task": tid,
            "variant_a_id": f"{tid}__{va['variant_id']}",
            "variant_b_id": f"{tid}__{vb['variant_id']}",
            "variant_a_path": str(va_dst.resolve()),
            "variant_b_path": str(vb_dst.resolve()),
            "variant_a_metrics": va.get("metrics", {}),
            "variant_b_metrics": vb.get("metrics", {}),
        }
        (pdir / "pair.json").write_text(json.dumps(pair_obj, indent=2) + "\n", encoding="utf-8")
        pair_entries.append(pair_obj)

    variants_path = stage1_dir / "variants.json"
    variants_path.write_text(
        json.dumps({"variants": variants_list, "summary": {"paired_tasks": len(paired_task_ids)}}, indent=2) + "\n",
        encoding="utf-8",
    )
    (pairs_dir / "pairs.json").write_text(json.dumps({"pairs": pair_entries}, indent=2) + "\n", encoding="utf-8")
    print(f"[Verus Stage 1 DONE] {len(pair_entries)} pairs written to {pairs_dir}", flush=True)

    # Stage 2: balanced x4 events + 1 completion round + pre_repair_check
    events_dir = out_root / "events"
    if not (events_dir / "manifest.json").is_file() or args.overwrite_stage2:
        gen = AgentMaintenanceEventGenerator(verus_project_root)
        gen.generate(
            MaintenanceEventGenerationConfig(
                variants_path=variants_path,
                dataset_dir=dataset_dir,
                output_dir=events_dir,
                events_per_task=4,
                agent_type="codex-cli",
                model=args.model,
                verus_path=verus_path,
                reasoning_effort=args.reasoning_effort,
                task_timeout_seconds=args.timeout_seconds,
                verus_timeout_seconds=args.verus_timeout,
                parallel=args.parallel,
                task_names=set(paired_task_ids),
                expose_reference_variant=False,
                overwrite=args.overwrite_stage2,
                target_complete_tasks=target_complete,
                completion_rounds=args.completion_rounds,
                balance_change_types=True,
            )
        )

    ev_manifest = json.loads((events_dir / "manifest.json").read_text(encoding="utf-8"))
    valid_by_task: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for rec in ev_manifest.get("events", []):
        if rec.get("valid"):
            ct = str(rec.get("normalized_change_type") or "")
            if ct in PAPER_CHANGE_TYPES and ct not in valid_by_task[rec["task"]]:
                valid_by_task[rec["task"]][ct] = rec

    complete_tasks = [tid for tid in paired_task_ids if len(valid_by_task[tid]) == 4][:target_complete]
    print(
        f"[Verus Stage 2 DONE] complete_4of4_tasks={len(complete_tasks)} (target={target_complete}) | "
        f"projects={dict(Counter(tid.split('__')[0] for tid in complete_tasks))}",
        flush=True,
    )
    if not complete_tasks:
        raise RuntimeError("Verus Stage 2 produced 0 complete 4-category tasks.")

    # Materialize selected pairs & selected events for Stage 3
    sel_pairs_dir = out_root / "pairs_selected"
    sel_events_dir = out_root / "events_selected"
    sel_pairs_dir.mkdir(parents=True, exist_ok=True)
    (sel_events_dir / "events").mkdir(parents=True, exist_ok=True)
    complete_set = set(complete_tasks)
    sel_pairs = [p for p in pair_entries if p["task"] in complete_set]
    (sel_pairs_dir / "pairs.json").write_text(json.dumps({"pairs": sel_pairs}, indent=2) + "\n", encoding="utf-8")

    sel_ev_records = []
    for tid in complete_tasks:
        for ct in PAPER_CHANGE_TYPES:
            rec = valid_by_task[tid][ct]
            src_dir = Path(rec["event_dir"])
            dst_dir = sel_events_dir / "events" / src_dir.name
            if dst_dir.exists():
                shutil.rmtree(dst_dir)
            shutil.copytree(src_dir, dst_dir)
            sel_ev_records.append({**rec, "event_dir": str(dst_dir.resolve())})
    (sel_events_dir / "repair_event_index.json").write_text(
        json.dumps({"events": sel_ev_records}, indent=2) + "\n", encoding="utf-8"
    )

    # Stage 3: symmetric repair with 300s hard budget + 3-way merge pre_repair short-circuit
    repairs_dir = out_root / "repairs"
    print(f"[Verus Stage 3] Running {len(sel_pairs) * 4 * 2} repair trials (parallel={args.parallel})...", flush=True)
    repair_summary = MaintenanceEventRepairRunner(verus_project_root).run(
        MaintenanceEventRepairConfig(
            pairs_dir=sel_pairs_dir,
            events_dir=sel_events_dir,
            output_dir=repairs_dir,
            agent_type="codex-cli",
            model=args.model,
            reasoning_effort=args.reasoning_effort,
            verus_path=verus_path,
            task_timeout_seconds=args.timeout_seconds,
            verus_timeout_seconds=args.verus_timeout,
            parallel=args.parallel,
            expose_oracle=False,
            overwrite=args.overwrite_stage3,
        )
    )
    print(f"[Verus Stage 3 DONE] summary={json.dumps(repair_summary, indent=2)}", flush=True)

    # Stage 4: Build repair dataset -> analysis/primary_comparisons.json
    analysis_dir = out_root / "analysis"
    analysis_dir.mkdir(parents=True, exist_ok=True)
    ds = build_repair_dataset(
        repairs_dir / "repair_results.json",
        sel_pairs_dir / "pairs.json",
        label_strategy="proof_adaptation_lines",
    )
    (analysis_dir / "primary_comparisons.json").write_text(
        json.dumps({"audit": ds.audit, "feature_names": ds.feature_names, "rows": ds.rows}, indent=2) + "\n",
        encoding="utf-8",
    )
    print(
        f"[Verus ANALYSIS DONE] strict_non_tie_rows={len(ds.rows)} across {ds.audit['strict_tasks']} tasks "
        f"(dropped={ds.audit['dropped_pair_events']})",
        flush=True,
    )


# =============================================================================
# ROCQ UNIFIED PIPELINE
# =============================================================================

def _prepare_rocq_balanced_pool(
    coqstoq_root: Path,
    pool_dir: Path,
    *,
    model: str,
    reasoning_effort: str,
    timeout: int,
    seed: int,
    limit_per_project: int,
) -> Path:
    """Discover all compilable CoqStoq projects in test-repos & val-repos, prepare tasks, and order round-robin."""
    pool_config = pool_dir / "pipeline_config.json"
    if pool_config.is_file():
        return pool_config

    from prepare_coqstoq_multi_project_agent_dataset import (
        _compile_all,
        _compile_one,
        _copy_project_files,
        _dependency_closure,
        _extract_tasks,
        _project_files,
        _project_spec,
    )
    from proofgauge_rocq.core.json_io import write_json
    from proofgauge_rocq.runners.rocq_runner import require_coqc

    require_coqc()
    pool_dir.mkdir(parents=True, exist_ok=True)
    workspace = pool_dir / "workspace"
    workspace.mkdir(parents=True, exist_ok=True)

    # Collect all non-empty CoqStoq project directories under test-repos/ and val-repos/
    # (Skip compcert if not cloned / needs custom OCaml build)
    candidates: list[tuple[str, Path]] = []
    for split in ("test-repos", "val-repos"):
        split_dir = coqstoq_root / split
        if not split_dir.is_dir():
            continue
        for sub in sorted(split_dir.iterdir()):
            if not sub.is_dir() or sub.name == "compcert":
                continue
            if any(sub.rglob("*.v")):
                candidates.append((sub.name, sub))

    print(f"[Rocq Prep] Scanning {len(candidates)} CoqStoq projects under {coqstoq_root}...", flush=True)

    def _prep_one_project(name: str, proj_dir: Path) -> tuple[str, list[dict[str, Any]], dict[str, Any] | None]:
        try:
            spec = _project_spec(name, source_root=proj_dir.parent)
        except Exception as exc:
            print(f"  [skip {name}] spec detection failed: {exc}", flush=True)
            return name, [], None
        proj_files = _project_files(spec)
        if not proj_files:
            return name, [], None
        proj_ws = workspace / spec.repo
        _copy_project_files(spec, proj_files, proj_ws)
        deps = _dependency_closure(spec, proj_files)
        raw_tasks = _extract_tasks(
            spec=spec,
            project_files=proj_files,
            project_workspace=proj_ws,
            base_dir=pool_dir,
            dependencies=deps,
            limit=0,
        )
        # Spread across source .v files in this project before compile-filtering up to limit_per_project
        for t in raw_tasks:
            t["source_file"] = str(t.get("source", ""))
        name_seed = seed + (int(hashlib.sha1(name.encode("utf-8")).hexdigest()[:8], 16) % 10007)
        ordered_raw = round_robin_by_group(raw_tasks, "source_file", seed=name_seed)
        proj_args = [spec.rocq_root_flag, str(spec.workspace_load_path), spec.logical_name]
        compile_cache: dict[Path, bool] = {}
        valid_tasks: list[dict[str, Any]] = []
        max_attempts = max(limit_per_project * 2, 160) if limit_per_project > 0 else len(ordered_raw)
        for task in ordered_raw[:max_attempts]:
            dependencies = [Path(str(item)) for item in task.get("compile_before", [])]
            if not _compile_all(workspace, proj_args, dependencies, 60, compile_cache):
                continue
            rel_task = Path(str(task["path"])).relative_to("workspace")
            if _compile_one(workspace, proj_args, rel_task, 60, compile_cache):
                task.pop("source_file", None)
                task["project"] = spec.repo
                valid_tasks.append(task)
                if limit_per_project > 0 and len(valid_tasks) >= limit_per_project:
                    break
        print(f"  [{spec.repo}] raw={len(raw_tasks)}, compilable={len(valid_tasks)}", flush=True)
        if not valid_tasks:
            return name, [], None
        meta = {
            "repo": spec.repo,
            "logical_name": spec.logical_name,
            "rocq_root_flag": spec.rocq_root_flag,
            "rocq_root": str(spec.rocq_root),
            "workspace_load_path": str(spec.workspace_load_path),
            "task_count": len(valid_tasks),
        }
        return name, valid_tasks, meta

    results_by_name: dict[str, tuple[list[dict[str, Any]], dict[str, Any] | None]] = {}
    with ThreadPoolExecutor(max_workers=min(8, max(1, len(candidates)))) as ex:
        futs = {ex.submit(_prep_one_project, name, proj_dir): name for name, proj_dir in candidates}
        for fut in as_completed(futs):
            name, valid_tasks, meta = fut.result()
            results_by_name[name] = (valid_tasks, meta)

    all_tasks: list[dict[str, Any]] = []
    coqc_args: list[str] = []
    manifest_projects: list[dict[str, Any]] = []
    for name, _ in candidates:
        valid_tasks, meta = results_by_name.get(name, ([], None))
        if valid_tasks and meta is not None:
            all_tasks.extend(valid_tasks)
            coqc_args.extend([meta["rocq_root_flag"], meta["workspace_load_path"], meta["logical_name"]])
            manifest_projects.append(meta)

    if not all_tasks:
        raise RuntimeError("No compilable CoqStoq tasks prepared.")

    balanced_tasks = round_robin_by_group(all_tasks, "project", seed=seed)
    config = {
        "dataset_id": f"coqstoq-unified-{len(manifest_projects)}proj",
        "repair_strategy": "codex_cli",
        "agent": {
            "type": "codex",
            "sandbox": "workspace-write",
            "approval": "never",
            "timeout_seconds": timeout,
            "reasoning_effort": reasoning_effort,
            "model": model,
        },
        "project": {
            "root": "workspace",
            "coqc_args": coqc_args,
            "compile_before": [],
            "timeout_seconds": 60,
        },
        "projects": manifest_projects,
        "agent_tasks": balanced_tasks,
        "variants": [],
        "events": [],
    }
    write_json(pool_config, config)
    print(
        f"[Rocq Prep DONE] {len(balanced_tasks)} balanced compilable tasks across {len(manifest_projects)} projects -> {pool_config}",
        flush=True,
    )
    return pool_config


def run_rocq_unified(args: argparse.Namespace) -> None:
    from dataclasses import replace
    from prepare_rq2_agent_events_from_rq1 import generate_complete
    from proofgauge_rocq.analysis.proof_diversity import normalize_proof_block, theorem_block
    from proofgauge_rocq.analysis.rq2_labels import LabelAnalysisConfig, RocqRQ2LabelAnalyzer
    from proofgauge_rocq.core.json_io import read_json, write_json
    from proofgauge_rocq.core.models import PipelineConfig
    from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor
    from proofgauge_rocq.pipelines.maintenance_events import (
        AgentEventGenerationConfig,
        AgentRocqMaintenanceEventGenerator,
    )
    from proofgauge_rocq.pipelines.rq1_agent_generation import RQ1AgentGenerationPipeline
    from proofgauge_rocq.pipelines.rq2_events import RQ2EventRepairPipeline

    out_root = (args.output_dir / "rocq").resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    pool_dir = args.rocq_pool_dir.resolve() if args.rocq_pool_dir else (out_root / "input_pool")
    base_config_path = _prepare_rocq_balanced_pool(
        coqstoq_root=args.coqstoq_root.resolve(),
        pool_dir=pool_dir,
        model=args.model,
        reasoning_effort=args.reasoning_effort,
        timeout=args.timeout_seconds,
        seed=args.seed,
        limit_per_project=args.rocq_limit_per_project,
    )

    base_raw = read_json(base_config_path)
    base_cfg = PipelineConfig.from_dict(base_raw, base_dir=base_config_path.parent)
    all_agent_tasks = list(base_cfg.agent_tasks)
    stage1_dir = out_root / "stage1"
    stage1_dir.mkdir(parents=True, exist_ok=True)

    stage1_target = args.stage1_target_tasks
    target_complete = args.target_tasks
    print(
        f"[Rocq] Balanced pool={len(all_agent_tasks)} tasks | stage1_target={stage1_target} | "
        f"target_complete={target_complete} | parallel={args.parallel}",
        flush=True,
    )

    rq1_pipe = RQ1AgentGenerationPipeline(base_cfg)
    extractor = TheoremBlockExtractor()
    distinct_by_task: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    all_variants_dict: list[dict[str, Any]] = []
    all_runs_dict: list[dict[str, Any]] = []

    def _run_rocq_attempt(task, sample_idx: int):
        res, run = rq1_pipe._run_sample(stage1_dir, task, sample_idx, resume_existing=True)
        return res.to_dict(), run.to_dict(), task.theorem_name

    cursor = 0
    wave_num = 0
    while len([t for t, d in distinct_by_task.items() if len(d) >= 2]) < stage1_target and cursor < len(all_agent_tasks):
        wave_num += 1
        needed = stage1_target - len([t for t, d in distinct_by_task.items() if len(d) >= 2])
        est_wave = max(12, int((needed * 1.35) + 4))
        wave_size = min(args.wave_size, est_wave, len(all_agent_tasks) - cursor)
        wave_tasks = all_agent_tasks[cursor : cursor + wave_size]
        cursor += wave_size

        initial_jobs = [(task, s) for task in wave_tasks for s in (0, 1)]
        print(f"[Rocq Stage 1] Wave {wave_num}: {len(wave_tasks)} tasks ({len(initial_jobs)} initial attempts)...", flush=True)
        with ThreadPoolExecutor(max_workers=args.parallel) as ex:
            futs = {ex.submit(_run_rocq_attempt, task, s): (task.task_id, s) for task, s in initial_jobs}
            for fut in as_completed(futs):
                vdict, rdict, thm = fut.result()
                all_variants_dict.append(vdict)
                all_runs_dict.append(rdict)
                if vdict["verifier"].get("success") is True and Path(vdict["path"]).is_file():
                    blk = theorem_block(Path(vdict["path"]).read_text(encoding="utf-8"), thm, extractor)
                    nh = hashlib.sha256(normalize_proof_block(blk).encode("utf-8")).hexdigest()
                    vdict["normalized_proof_hash"] = nh
                    distinct_by_task[vdict["task_id"]].setdefault(nh, vdict)

        # Completion attempts (2..candidate_budget-1) for wave tasks with exactly 1 distinct verified variant
        comp_jobs = []
        for task in wave_tasks:
            if len(distinct_by_task[task.task_id]) == 1:
                for s in range(2, args.candidate_budget):
                    comp_jobs.append((task, s))
        if comp_jobs:
            print(f"[Rocq Stage 1] Wave {wave_num} completions: {len(comp_jobs)} attempts...", flush=True)
            with ThreadPoolExecutor(max_workers=args.parallel) as ex:
                futs = {ex.submit(_run_rocq_attempt, task, s): (task.task_id, s) for task, s in comp_jobs}
                for fut in as_completed(futs):
                    vdict, rdict, thm = fut.result()
                    all_variants_dict.append(vdict)
                    all_runs_dict.append(rdict)
                    if vdict["verifier"].get("success") is True and Path(vdict["path"]).is_file():
                        blk = theorem_block(Path(vdict["path"]).read_text(encoding="utf-8"), thm, extractor)
                        nh = hashlib.sha256(normalize_proof_block(blk).encode("utf-8")).hexdigest()
                        vdict["normalized_proof_hash"] = nh
                        distinct_by_task[vdict["task_id"]].setdefault(nh, vdict)

        ready_tasks = [t.task_id for t in all_agent_tasks[:cursor] if len(distinct_by_task[t.task_id]) >= 2]
        print(
            f"[Rocq Stage 1] After wave {wave_num}: attempted={cursor} tasks, "
            f"paired_ready={len(ready_tasks)}/{stage1_target}",
            flush=True,
        )

    paired_task_ids = [t.task_id for t in all_agent_tasks[:cursor] if len(distinct_by_task[t.task_id]) >= 2][:stage1_target]
    if not paired_task_ids:
        raise RuntimeError("Rocq Stage 1 produced 0 tasks with >=2 distinct verified variants.")

    # Select 1 pair (2 most distinct verified variants) per task, normalized as agent_sample_01 / agent_sample_02
    selected_variants: list[dict[str, Any]] = []
    for tid in paired_task_ids:
        uniq = list(distinct_by_task[tid].values())
        va, vb = _pick_most_distinct_pair(
            uniq,
            lambda rec: theorem_block(Path(rec["path"]).read_text(encoding="utf-8"), rec["theorem_name"], extractor),
        )
        selected_variants.append({**va, "variant_id": "agent_sample_01"})
        selected_variants.append({**vb, "variant_id": "agent_sample_02"})

    rq1_json_path = stage1_dir / "selected_agent_variants.json"
    write_json(
        rq1_json_path,
        {
            "dataset_id": base_cfg.dataset_id,
            "samples": 2,
            "candidate_budget": args.candidate_budget,
            "max_workers": args.parallel,
            "agent": base_cfg.agent.__dict__,
            "variants": selected_variants,
            "all_variants_count": len(all_variants_dict),
        },
    )
    print(f"[Rocq Stage 1 DONE] {len(paired_task_ids)} tasks (2 variants each) -> {rq1_json_path}", flush=True)

    # Stage 2: balanced x4 events + 1 completion round + pre_repair_check (EXACT mirror of Verus!)
    events_dir = out_root / "events"
    events_config_path = events_dir / "rq2_event_config.json"
    if not events_config_path.is_file() or args.overwrite_stage2:
        gen = AgentRocqMaintenanceEventGenerator()
        ev_cfg = AgentEventGenerationConfig(
            base_config_path=base_config_path,
            rq1_json_path=rq1_json_path,
            output_config_path=events_config_path,
            events_per_task=4,
            max_workers=args.parallel,
            limit=len(paired_task_ids),
            agent_type="codex",
            model=args.model,
            reasoning_effort=args.reasoning_effort,
            timeout_seconds=args.timeout_seconds,
            balance_change_types=True,
            overwrite=args.overwrite_stage2,
        )
        summary = generate_complete(gen, ev_cfg, target=target_complete, rounds=args.completion_rounds)
        print(f"[Rocq Stage 2 DONE] {json.dumps(summary, indent=2)}", flush=True)

    # Stage 3: symmetric repair with 300s hard budget + pre_repair short-circuit
    repairs_dir = out_root / "repairs"
    ev_cfg_obj = PipelineConfig.from_dict(
        read_json(events_config_path),
        base_dir=events_config_path.parent,
    )
    print(
        f"[Rocq Stage 3] Running {len(ev_cfg_obj.events) * 2} repair trials "
        f"(parallel={args.parallel}, timeout={ev_cfg_obj.agent.timeout_seconds}s)...",
        flush=True,
    )
    RQ2EventRepairPipeline(ev_cfg_obj).run(repairs_dir, max_workers=args.parallel)

    # Stage 4: Labels & primary_comparisons.json
    analysis_dir = out_root / "analysis"
    analysis_dir.mkdir(parents=True, exist_ok=True)
    analyzer = RocqRQ2LabelAnalyzer()
    analysis = analyzer.analyze(
        LabelAnalysisConfig(
            config_path=events_config_path,
            repair_results_path=repairs_dir / "repair_results.json",
            output_dir=analysis_dir,
            tag="unified",
        )
    )
    write_json(analysis_dir / "pair_labels.json", analysis)
    strict_rows = analysis["strategies"]["survival_aware_proof_adaptation"]["strict_rows"]
    primary_rows = []
    for row in strict_rows:
        primary_rows.append({
            **row,
            "task": row["task_id"],
            "pair_id": f"{row['task_id']}__{row['variant_a']}__{row['variant_b']}",
        })
    write_json(
        analysis_dir / "primary_comparisons.json",
        {
            "dataset_id": ev_cfg_obj.dataset_id,
            "summary": analysis["strategies"]["survival_aware_proof_adaptation"]["summary"],
            "rows": primary_rows,
        },
    )
    print(
        f"[Rocq ANALYSIS DONE] strict_non_tie_rows={len(primary_rows)} across "
        f"{len({r['task'] for r in primary_rows})} tasks",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Run unified symmetric Verus + Rocq ProofGAUGE protocol.")
    parser.add_argument("--arm", choices=["verus", "rocq", "both"], required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--target-tasks", type=int, default=200, help="Target complete 4-event tasks (Tier-A=200, Pilot=15)")
    parser.add_argument("--stage1-target-tasks", type=int, default=0, help="Stage 1 headroom target (default: ceil(target_tasks * 1.25))")
    parser.add_argument("--candidate-budget", type=int, default=4)
    parser.add_argument("--completion-rounds", type=int, default=2)
    parser.add_argument("--wave-size", type=int, default=32)
    parser.add_argument("--model", default="gpt-6.1-terra")
    parser.add_argument("--reasoning-effort", default="high")
    parser.add_argument("--timeout-seconds", type=int, default=300)
    parser.add_argument("--verus-timeout", type=int, default=90)
    parser.add_argument("--parallel", type=int, default=24)
    parser.add_argument("--seed", type=int, default=20261214)
    parser.add_argument("--verus-path", default=None)
    parser.add_argument("--coqstoq-root", type=Path, default=Path.home() / "CoqStoq")
    parser.add_argument("--rocq-pool-dir", type=Path, default=None, help="Optional reusable prepared CoqStoq task pool directory.")
    parser.add_argument("--rocq-limit-per-project", type=int, default=80)
    parser.add_argument("--overwrite-stage2", action="store_true")
    parser.add_argument("--overwrite-stage3", action="store_true")
    args = parser.parse_args()

    if args.stage1_target_tasks <= 0:
        args.stage1_target_tasks = max(args.target_tasks + 5, int(round(args.target_tasks * 1.25)))

    if args.arm in ("verus", "both"):
        run_verus_unified(args)
    if args.arm in ("rocq", "both"):
        run_rocq_unified(args)


if __name__ == "__main__":
    main()
