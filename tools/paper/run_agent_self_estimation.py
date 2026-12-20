#!/usr/bin/env python3
"""Run Table V (Agent Self-Estimation) across Verus and Rocq primary comparison pairs.

Reads only pre-repair variant files (A, B) and the public maintenance event description.
No oracle proofs, repair outputs, or structured feature scores are exposed to the agent.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import shutil
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
from proofgauge.agent_retry import run_agent_command
from proofgauge.codex_runner import build_codex_exec_command, detect_codex_cli_version

SCHEMA_PATH = REPO / "data/frozen/paper-results/agent-self-estimation/agent_estimate.schema.json"


def _build_prompt(arm: str, event_meta: dict[str, Any]) -> str:
    lang = "Verus (Rust)" if arm == "verus" else "Rocq (Coq)"
    ext = "rs" if arm == "verus" else "v"
    return f"""You are estimating relative future repair cost for two verified {lang} proof variants before running repair.

Files in this workspace (read-only):
- `variant_A.{ext}`: verified proof variant A before the maintenance event
- `variant_B.{ext}`: verified proof variant B before the maintenance event
- `event.json`: public maintenance event description
- `changed_task.{ext}` (if present): public post-event task shape without an oracle proof

Event summary:
- event_id: {event_meta.get('event_id', '')}
- change_type: {event_meta.get('event_type', '')}
- intent: {event_meta.get('intent', '')}

Task:
Compare `variant_A.{ext}` and `variant_B.{ext}` and estimate which variant will require fewer proof-local edited lines (PLE) and less repair time to adapt after this maintenance event.
Do NOT edit any files. Inspect only the files in the current directory.
Return ONLY a single valid JSON object matching the required schema (no markdown fences, no extra text):
{{
  "easier_variant": "A" | "B" | "tie",
  "estimated_repair_minutes_A": <number >= 0>,
  "estimated_repair_minutes_B": <number >= 0>,
  "estimated_proof_adaptation_lines_A": <number >= 0>,
  "estimated_proof_adaptation_lines_B": <number >= 0>,
  "confidence": <number in [0, 1]>,
  "rationale": "<concise explanation, <= 1200 chars>",
  "key_factors_A": ["<up to 6 factors>"],
  "key_factors_B": ["<up to 6 factors>"]
}}"""


def _parse_estimate_json(text: str) -> tuple[dict[str, Any] | None, str]:
    raw = text.strip()
    if not raw:
        return None, "empty_response"
    if raw.startswith("```"):
        lines = [ln for ln in raw.splitlines() if not ln.strip().startswith("```")]
        raw = "\n".join(lines).strip()
    start = raw.find("{")
    end = raw.rfind("}")
    if start == -1 or end == -1 or end <= start:
        return None, "no_json_object"
    try:
        obj = json.loads(raw[start : end + 1])
    except json.JSONDecodeError as exc:
        return None, f"json_decode_error: {exc}"
    required = {
        "easier_variant",
        "estimated_repair_minutes_A",
        "estimated_repair_minutes_B",
        "estimated_proof_adaptation_lines_A",
        "estimated_proof_adaptation_lines_B",
        "confidence",
        "rationale",
        "key_factors_A",
        "key_factors_B",
    }
    missing = sorted(required - set(obj))
    if missing:
        return None, f"missing_fields: {missing}"
    if obj.get("easier_variant") not in {"A", "B", "tie"}:
        return None, f"invalid_easier_variant: {obj.get('easier_variant')}"
    return obj, ""


def _choice_pred(estimate: dict[str, Any] | None) -> int | None:
    if not estimate:
        return None
    val = estimate.get("easier_variant")
    if val == "A":
        return 1
    if val == "B":
        return 0
    return None


def _numeric_pred(a: Any, b: Any) -> tuple[int | None, float | None]:
    try:
        fa, fb = float(a), float(b)
    except (TypeError, ValueError):
        return None, None
    if not (math.isfinite(fa) and math.isfinite(fb)):
        return None, None
    score = fb - fa  # positive means A is cheaper (smaller)
    if fa < fb:
        return 1, score
    if fb < fa:
        return 0, score
    return None, 0.0


def _selected_cost(pred: int | None, cost_a: float, cost_b: float) -> float:
    if pred == 1:
        return cost_a
    if pred == 0:
        return cost_b
    return 0.5 * (cost_a + cost_b)


def _evaluate_pair(
    job: dict[str, Any],
    *,
    model: str,
    reasoning_effort: str,
    timeout: int,
) -> dict[str, Any]:
    arm = job["arm"]
    ext = "rs" if arm == "verus" else "v"
    with tempfile.TemporaryDirectory(prefix=f"pg_est_{arm}_") as tmpdir:
        tmp = Path(tmpdir)
        shutil.copy2(job["variant_a_path"], tmp / f"variant_A.{ext}")
        shutil.copy2(job["variant_b_path"], tmp / f"variant_B.{ext}")
        if job.get("event_json_path") and Path(job["event_json_path"]).is_file():
            shutil.copy2(job["event_json_path"], tmp / "event.json")
        else:
            (tmp / "event.json").write_text(json.dumps(job["event_meta"], indent=2), encoding="utf-8")
        if job.get("changed_task_path") and Path(job["changed_task_path"]).is_file():
            shutil.copy2(job["changed_task_path"], tmp / f"changed_task.{ext}")

        stream_path = tmp / "codex.stream.jsonl"
        stderr_path = tmp / "codex.stderr.txt"
        last_msg_path = tmp / "codex.last.txt"
        cmd = build_codex_exec_command(
            prompt=_build_prompt(arm, job["event_meta"]),
            workdir=tmp,
            last_message_path=last_msg_path,
            model=model,
            reasoning_effort=reasoning_effort,
            sandbox="read-only",
            approval="never",
            json_output=True,
        )
        execution = run_agent_command(
            cmd,
            workdir=tmp,
            stdout=stream_path,
            stderr=stderr_path,
            last_message=last_msg_path,
            timeout=timeout,
        )
        raw_text = last_msg_path.read_text(encoding="utf-8", errors="replace") if last_msg_path.is_file() else ""
        estimate, parse_error = _parse_estimate_json(raw_text)

    ca = float(job["label_score_a"])
    cb = float(job["label_score_b"])
    ch_pred = _choice_pred(estimate)
    min_pred, min_score = (
        _numeric_pred(estimate["estimated_repair_minutes_A"], estimate["estimated_repair_minutes_B"])
        if estimate else (None, None)
    )
    line_pred, line_score = (
        _numeric_pred(estimate["estimated_proof_adaptation_lines_A"], estimate["estimated_proof_adaptation_lines_B"])
        if estimate else (None, None)
    )

    return {
        "status": "ok" if estimate is not None and execution.exit_code == 0 else "error",
        "arm": arm,
        "row_index": job["row_index"],
        "task": job["task"],
        "pair_id": job["pair_id"],
        "event_id": job["event_id"],
        "event_type": job["event_type"],
        "label_a_better": int(job["label_a_better"]),
        "label_score_a": ca,
        "label_score_b": cb,
        "label_score_gap": abs(ca - cb),
        "relative_label_gap": abs(ca - cb) / max(ca, cb, 1e-9),
        "codex_exit_code": execution.exit_code,
        "codex_elapsed_seconds": execution.elapsed_seconds,
        "estimate": estimate,
        "parse_error": parse_error,
        "agent_choice_prediction": "" if ch_pred is None else ch_pred,
        "agent_minutes_prediction": "" if min_pred is None else min_pred,
        "agent_lines_prediction": "" if line_pred is None else line_pred,
        "agent_minutes_score": min_score,
        "agent_lines_score": line_score,
        "agent_choice_selected_cost": _selected_cost(ch_pred, ca, cb),
        "agent_minutes_selected_cost": _selected_cost(min_pred, ca, cb),
        "agent_lines_selected_cost": _selected_cost(line_pred, ca, cb),
    }


def _summarize_table_v(records: list[dict[str, Any]], *, seed: int = 20260627, samples: int = 2000) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    table_rows: list[dict[str, Any]] = []
    boot_rows: list[dict[str, Any]] = []
    rng = np.random.default_rng(seed)

    for arm in sorted({r["arm"] for r in records}):
        group = [r for r in records if r["arm"] == arm]
        n = len(group)
        by_task: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for r in group:
            by_task[r["task"]].append(r)
        task_keys = sorted(by_task)

        for method, label in (
            ("agent_choice", "Direct choice"),
            ("agent_minutes", "Estimated minutes"),
            ("agent_lines", "Estimated PLE lines"),
        ):
            col = f"{method}_prediction"
            cost_col = f"{method}_selected_cost"
            called = [r for r in group if r[col] in (0, 1)]
            correct_called = sum(int(r[col] == r["label_a_better"]) for r in called)
            random_cost = sum(0.5 * (r["label_score_a"] + r["label_score_b"]) for r in group) / n
            oracle_cost = sum(min(r["label_score_a"], r["label_score_b"]) for r in group) / n
            selected_cost = sum(float(r[cost_col]) for r in group) / n
            recovery = (random_cost - selected_cost) / max(random_cost - oracle_cost, 1e-12)
            acc_called = correct_called / len(called) if called else math.nan
            acc_fallback = (correct_called + 0.5 * (n - len(called))) / n

            # Task-cluster bootstrap CIs
            boot_acc_fb, boot_rec, boot_cost = [], [], []
            for _ in range(samples):
                picked = rng.choice(task_keys, size=len(task_keys), replace=True)
                sample_rows = [row for t in picked for row in by_task[t]]
                sn = len(sample_rows)
                scalled = [r for r in sample_rows if r[col] in (0, 1)]
                scorrect = sum(int(r[col] == r["label_a_better"]) for r in scalled)
                boot_acc_fb.append((scorrect + 0.5 * (sn - len(scalled))) / sn)
                sr = sum(0.5 * (r["label_score_a"] + r["label_score_b"]) for r in sample_rows) / sn
                so = sum(min(r["label_score_a"], r["label_score_b"]) for r in sample_rows) / sn
                sc = sum(float(r[cost_col]) for r in sample_rows) / sn
                boot_cost.append(sc)
                boot_rec.append((sr - sc) / max(sr - so, 1e-12))

            table_rows.append({
                "arm": arm,
                "method": method,
                "label": label,
                "n": n,
                "tasks": len(task_keys),
                "called": len(called),
                "coverage": len(called) / n,
                "correct_called": correct_called,
                "accuracy_called": acc_called,
                "accuracy_random_fallback": acc_fallback,
                "random_cost": random_cost,
                "oracle_cost": oracle_cost,
                "selected_cost": selected_cost,
                "regret_recovery_random_fallback": recovery,
            })
            boot_rows.append({
                "arm": arm,
                "method": method,
                "accuracy_fallback_ci_low": float(np.percentile(boot_acc_fb, 2.5)),
                "accuracy_fallback_ci_high": float(np.percentile(boot_acc_fb, 97.5)),
                "selected_cost_ci_low": float(np.percentile(boot_cost, 2.5)),
                "selected_cost_ci_high": float(np.percentile(boot_cost, 97.5)),
                "recovery_ci_low": float(np.percentile(boot_rec, 2.5)),
                "recovery_ci_high": float(np.percentile(boot_rec, 97.5)),
            })
    return table_rows, boot_rows


def _load_jobs(args: argparse.Namespace) -> list[dict[str, Any]]:
    jobs: list[dict[str, Any]] = []
    arms = {a.strip() for a in args.arms.split(",") if a.strip()}

    if "verus" in arms and args.verus_primary and args.verus_primary.is_file():
        primary = json.loads(args.verus_primary.read_text(encoding="utf-8"))["rows"]
        pairs = {
            p["pair_id"]: p
            for p in json.loads(args.verus_pairs.read_text(encoding="utf-8"))["pairs"]
        }
        ev_idx = {
            e["event_id"]: e
            for e in json.loads(args.verus_events.read_text(encoding="utf-8")).get("events", [])
            if e.get("valid", True)
        }
        for idx, row in enumerate(primary):
            pair = pairs[row["pair_id"]]
            ev = ev_idx.get(row["event_id"], {})
            ev_dir = Path(ev["event_dir"]) if ev.get("event_dir") else None
            ev_json_path = ev_dir / "event.json" if ev_dir else None
            ev_meta = json.loads(ev_json_path.read_text(encoding="utf-8")) if ev_json_path and ev_json_path.is_file() else {}
            ev_meta.setdefault("event_id", row["event_id"])
            ev_meta.setdefault("event_type", row["event_type"])
            jobs.append({
                "arm": "verus",
                "row_index": idx,
                "task": row["task"],
                "pair_id": row["pair_id"],
                "event_id": row["event_id"],
                "event_type": row["event_type"],
                "label_a_better": row["label_a_better"],
                "label_score_a": row["label_score_a"],
                "label_score_b": row["label_score_b"],
                "variant_a_path": str(Path(pair["variant_a_path"]).resolve()),
                "variant_b_path": str(Path(pair["variant_b_path"]).resolve()),
                "event_json_path": str(ev_json_path.resolve()) if ev_json_path and ev_json_path.is_file() else None,
                "changed_task_path": str((ev_dir / "changed_task.rs").resolve()) if ev_dir and (ev_dir / "changed_task.rs").is_file() else None,
                "event_meta": ev_meta,
            })

    if "rocq" in arms and args.rocq_primary and args.rocq_primary.is_file():
        primary = json.loads(args.rocq_primary.read_text(encoding="utf-8"))["rows"]
        cfg = json.loads(args.rocq_config.read_text(encoding="utf-8"))
        cfg_dir = args.rocq_config.resolve().parent
        variants = {(v["task_id"], v["variant_id"]): v for v in cfg.get("variants", [])}
        events = {e["event_id"]: e for e in cfg.get("events", [])}
        for idx, row in enumerate(primary):
            task = row.get("task") or row.get("task_id")
            va_id = row.get("variant_a", "agent_sample_01")
            vb_id = row.get("variant_b", "agent_sample_02")
            va = variants[(task, va_id)]
            vb = variants[(task, vb_id)]
            ev = events.get(row["event_id"], {})
            va_path = Path(va["path"])
            vb_path = Path(vb["path"])
            if not va_path.is_absolute():
                va_path = (cfg_dir / va_path).resolve()
            if not vb_path.is_absolute():
                vb_path = (cfg_dir / vb_path).resolve()
            chg = (ev.get("edit") or {}).get("changed_task_path")
            chg_path = None
            if chg:
                p = Path(chg)
                chg_path = p if p.is_absolute() else (cfg_dir / p).resolve()
            jobs.append({
                "arm": "rocq",
                "row_index": idx,
                "task": task,
                "pair_id": row.get("pair_id") or f"{task}__{va_id}__{vb_id}",
                "event_id": row["event_id"],
                "event_type": row["event_type"],
                "label_a_better": row["label_a_better"],
                "label_score_a": row["label_score_a"],
                "label_score_b": row["label_score_b"],
                "variant_a_path": str(va_path),
                "variant_b_path": str(vb_path),
                "event_json_path": None,
                "changed_task_path": str(chg_path) if chg_path and chg_path.is_file() else None,
                "event_meta": {
                    "event_id": row["event_id"],
                    "event_type": row["event_type"],
                    "intent": ev.get("description", ""),
                    "theorem": (ev.get("edit") or {}).get("theorem_name", ""),
                    "statement": (ev.get("edit") or {}).get("statement", ""),
                },
            })

    return jobs


def _write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    cols = [k for k in rows[0] if k != "estimate"]
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=cols, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Table V Agent Self-Estimation baseline.")
    parser.add_argument("--arms", default="verus,rocq")
    parser.add_argument("--verus-primary", type=Path, default=None)
    parser.add_argument("--verus-pairs", type=Path, default=None)
    parser.add_argument("--verus-events", type=Path, default=None)
    parser.add_argument("--rocq-primary", type=Path, default=None)
    parser.add_argument("--rocq-config", type=Path, default=None)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--model", default="gpt-6.1-terra")
    parser.add_argument("--reasoning-effort", default="high")
    parser.add_argument("--timeout-seconds", type=int, default=240)
    parser.add_argument("--parallel", type=int, default=24)
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args()

    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    jsonl_path = out / "agent_estimates.jsonl"

    jobs = _load_jobs(args)
    if args.limit > 0:
        jobs = jobs[: args.limit]

    # Resume support by (arm, pair_id, event_id)
    existing: dict[tuple[str, str, str], dict[str, Any]] = {}
    if jsonl_path.is_file():
        for line in jsonl_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            if rec.get("status") == "ok":
                existing[(rec["arm"], rec["pair_id"], rec["event_id"])] = rec

    pending = [
        j for j in jobs if (j["arm"], j["pair_id"], j["event_id"]) not in existing
    ]
    print(f"Table V self-estimation: total={len(jobs)}, resumed={len(existing)}, pending={len(pending)}", flush=True)

    results_by_key = dict(existing)
    if pending:
        with ThreadPoolExecutor(max_workers=max(1, args.parallel)) as executor:
            futures = {
                executor.submit(
                    _evaluate_pair,
                    job,
                    model=args.model,
                    reasoning_effort=args.reasoning_effort,
                    timeout=args.timeout_seconds,
                ): job
                for job in pending
            }
            done = 0
            for future in as_completed(futures):
                rec = future.result()
                results_by_key[(rec["arm"], rec["pair_id"], rec["event_id"])] = rec
                done += 1
                if done % 25 == 0 or done == len(pending):
                    with jsonl_path.open("w", encoding="utf-8") as ckpt_h:
                        for j in jobs:
                            k = (j["arm"], j["pair_id"], j["event_id"])
                            if k in results_by_key:
                                ckpt_h.write(json.dumps(results_by_key[k]) + "\n")
                    print(f"  completed {done}/{len(pending)}", flush=True)

    ordered = [results_by_key[(j["arm"], j["pair_id"], j["event_id"])] for j in jobs]
    with jsonl_path.open("w", encoding="utf-8") as handle:
        for rec in ordered:
            handle.write(json.dumps(rec) + "\n")
    _write_csv(out / "agent_estimates.csv", ordered)

    table_rows, boot_rows = _summarize_table_v(ordered)
    _write_csv(out / "paper_table_v_agent_baseline.csv", table_rows)
    _write_csv(out / "task_bootstrap_agent_cost_ci.csv", boot_rows)

    manifest = {
        "created_at": datetime.now(timezone.utc).isoformat(),
        "agent": "codex-cli",
        "codex_cli_version": detect_codex_cli_version(),
        "model": args.model,
        "reasoning_effort": args.reasoning_effort,
        "parallel": args.parallel,
        "timeout_seconds": args.timeout_seconds,
        "arms": sorted({r["arm"] for r in ordered}),
        "rows": len(ordered),
        "prompt_policy": {
            "oracle_exposed": False,
            "repair_outputs_exposed": False,
            "structured_features_exposed": False,
            "agent_may_edit": False,
        },
    }
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (out / "summary.json").write_text(
        json.dumps({"table_v": table_rows, "bootstrap_ci": boot_rows}, indent=2) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(table_rows, indent=2))


if __name__ == "__main__":
    main()
