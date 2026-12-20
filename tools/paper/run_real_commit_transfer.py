#!/usr/bin/env python3
"""Automated, zero-cherry-picking Real-Commit Transfer benchmark (Table VI).

Protocol (100% blind to repair outcomes, symmetric across Verus and Rocq):
1. Pre-repair commit mining (`mined_rocq.json` / `mined_verus.json`):
   Deterministic static + verifier checks (localized non-proof + proof change,
   both parent and child pass our pinned verifier, zero new proof escapes).
2. Stage 1 — Pre-commit alternative proof generation (strictly blind to child):
   Variant A = historical human parent proof.
   Variant B = alternative verifier-accepted proof generated on `parent` by
   Codex CLI (`gpt-6.1-terra`, high effort) without seeing `child`, audited for
   distinctness, statement/spec preservation, and zero escapes.
3. Stage 2 — Masked real-commit evolution + paired blind repair:
   Apply the exact non-proof real-commit change to both Variant A and Variant B
   (hiding the child commit's human proof solution), run pre-repair verification
   check (0 PLE short-circuit if already verified), then repair with Codex CLI
   (`gpt-6.1-terra`, high effort, 300s strict budget), verify, audit consistency,
   and measure `changed -> final` PLE.
4. Stage 3 — Zero-shot frozen selector transfer scoring:
   Train the exact Table II/III unified primary classifier strictly on the
   controlled `full_v1` benchmark (`full_atomic_v2` + `prob_random_forest` on
   both Verus and Rocq) with ZERO retraining or tuning on real commits, and
   score ALL audited non-tie real-commit comparisons (plus failure-aware rows).
"""
from __future__ import annotations

import argparse
import difflib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np
from sklearn.metrics import roc_auc_score

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
sys.path.insert(0, str(REPO / "engines/verus/src"))
sys.path.insert(0, str(REPO / "engines/rocq/src"))
sys.path.insert(0, str(REPO / "tools/paper"))

from proofgauge.agent_retry import run_agent_command
from proofgauge.codex_runner import build_codex_exec_command, parse_codex_stream
from proofgauge_rocq.analysis import rq2_labels
from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor, _proof_start_index
from proofgauge_verus.analysis.repair_features import compute_repair_diff_burden, extract_atomic_features
from proofgauge_verus.analysis.experiment_audit import RepairConsistencyAuditor
import build_feature_views as bfv
import endpoint_model_comparison as emc


ROCQ_ESCAPE_RE = re.compile(r"\b(?:Admitted|admit|Axiom|Parameter|Abort)\b")
VERUS_ESCAPE_RE = re.compile(r"\b(?:admit\s*\(|assume\s*\(|external_body)\b")


def _write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def _read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _strip_comments_ws(text: str, *, lang: str) -> str:
    if lang == "rocq":
        text = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    else:
        text = re.sub(r"//.*", " ", text)
        text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"\s+", " ", text).strip()


def _run_codex(prompt: str, workdir: Path, out_prefix: Path, *, model: str, effort: str, timeout: int, add_dirs: list[Path] | None = None) -> dict[str, Any]:
    stream_path = out_prefix.with_suffix(".stream.jsonl")
    stderr_path = out_prefix.with_suffix(".stderr.txt")
    last_path = out_prefix.with_suffix(".last.txt")
    cmd = build_codex_exec_command(
        prompt=prompt,
        workdir=workdir,
        last_message_path=last_path,
        model=model,
        reasoning_effort=effort,
        sandbox="workspace-write",
        approval="never",
        add_dirs=[str(d) for d in (add_dirs or [])],
        json_output=True,
    )
    ex = run_agent_command(
        cmd,
        workdir=workdir,
        stdout=stream_path,
        stderr=stderr_path,
        last_message=last_path,
        timeout=timeout,
    )
    m = parse_codex_stream(stream_path, stderr_path=stderr_path, model=model, reasoning_effort=effort)
    return {
        "exit_code": ex.exit_code,
        "elapsed_seconds": ex.elapsed_seconds,
        "total_tokens": m.total_tokens,
        "model": model,
        "reasoning_effort": effort,
    }


def _git_show(repo: Path, rev_path: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), "show", rev_path], text=True)


def _changed_symbols(before: str, after: str) -> list[str]:
    diff_lines = list(difflib.unified_diff(before.splitlines(), after.splitlines(), n=0))
    toks: list[str] = []
    seen: set[str] = set()
    for ln in diff_lines:
        if ln.startswith(("+++", "---", "@@")):
            continue
        if ln.startswith(("+", "-")):
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']{2,}", ln[1:]):
                if tok not in seen and tok not in {"Proof", "Qed", "Defined", "Lemma", "Theorem", "forall", "exists", "assert", "proof", "spec", "requires", "ensures", "let", "pub", "mut", "self"}:
                    seen.add(tok)
                    toks.append(tok)
    return toks[:25]


# =============================================================================
# ROCQ REAL-COMMIT EXECUTION
# =============================================================================

def _verify_rocq(file_path: Path, coqc_args: list[str], cwd: Path, timeout: int = 60) -> tuple[bool, str]:
    try:
        r = subprocess.run(["coqc", *coqc_args, str(file_path)], cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return r.returncode == 0, (r.stderr or r.stdout or "")[-1000:]
    except subprocess.TimeoutExpired:
        return False, "timeout"


def _rocq_proof_ple(changed_src: str, final_src: str, theorem_name: str, extractor: TheoremBlockExtractor) -> int | None:
    try:
        b1 = extractor.find(changed_src, theorem_name)
        b2 = extractor.find(final_src, theorem_name)
    except Exception:
        return None
    l1 = b1.text.splitlines()
    l2 = b2.text.splitlines()
    p1 = l1[_proof_start_index(l1):]
    p2 = l2[_proof_start_index(l2):]
    diff = [ln for ln in difflib.unified_diff(p1, p2, n=0) if (ln.startswith("+") or ln.startswith("-")) and not ln.startswith(("+++", "---"))]
    return len(diff)


def _process_rocq_commit(
    item: dict[str, Any],
    *,
    out_dir: Path,
    coqstoq_root: Path,
    ws_root: Path,
    model: str,
    effort: str,
    timeout: int,
) -> dict[str, Any]:
    cid = item["commit_id"]
    cdir = out_dir / "rocq" / cid
    done_path = cdir / "record.json"
    if done_path.is_file():
        return _read_json(done_path)

    cdir.mkdir(parents=True, exist_ok=True)
    extractor = TheoremBlockExtractor()
    repo_root = None
    for sub in ("val-repos", "test-repos", "cutoff-repos"):
        cand = coqstoq_root / sub / item["repo"]
        if (cand / ".git").exists():
            repo_root = cand
            break
    assert repo_root is not None
    parent_src = _git_show(repo_root, f"{item['sha']}^:{item['rel_path']}")
    child_src = _git_show(repo_root, f"{item['sha']}:{item['rel_path']}")
    thm = item["theorem_name"]
    coqc_args = list(item["coqc_args"])

    (cdir / "parent.v").write_text(parent_src, encoding="utf-8")
    (cdir / "child.v").write_text(child_src, encoding="utf-8")

    pblk = extractor.find(parent_src, thm)
    plines = pblk.text.splitlines()
    p_stmt = "\n".join(plines[: _proof_start_index(plines)]).strip()
    p_proof = "\n".join(plines[_proof_start_index(plines) :]).strip()

    cblk = extractor.find(child_src, thm)
    clines = cblk.text.splitlines()
    c_stmt = "\n".join(clines[: _proof_start_index(clines)]).strip()
    c_proof = "\n".join(clines[_proof_start_index(clines) :]).strip()

    # Stage 1: Blind Variant B generation on parent_src ONLY
    gen_dir = cdir / "stage1_gen"
    gen_dir.mkdir(parents=True, exist_ok=True)
    vb_file = gen_dir / "variant_b.v"
    vb_file.write_text(parent_src, encoding="utf-8")
    coqc_str = " ".join(coqc_args)
    gen_prompt = f"""You are generating an alternative, structurally distinct Coq proof for theorem `{thm}` in `variant_b.v`.

Rules:
- Edit ONLY the proof body of `{thm}` in `variant_b.v`.
- Keep the theorem statement of `{thm}`, all imports, definitions, and all other theorems/lemmas byte-identical.
- Produce a genuinely different proof strategy or tactic structure than the existing proof (not just whitespace/comment edits).
- Do NOT use `Admitted`, `admit`, `Axiom`, `Parameter`, or `Abort`.
- Verify with:
  opam exec --switch=coq-8.18 -- coqc {coqc_str} variant_b.v

Stop as soon as `variant_b.v` verifies cleanly."""

    gen_meta = _run_codex(gen_prompt, gen_dir, gen_dir / "codex_gen", model=model, effort=effort, timeout=timeout)
    vb_src = vb_file.read_text(encoding="utf-8") if vb_file.is_file() else ""
    vb_ok, vb_err = _verify_rocq(vb_file, coqc_args, gen_dir, timeout=60)
    vb_distinct = False
    vb_clean = False
    vb_proof = ""
    if vb_ok:
        try:
            bblk = extractor.find(vb_src, thm)
            blines = bblk.text.splitlines()
            b_stmt = "\n".join(blines[: _proof_start_index(blines)]).strip()
            vb_proof = "\n".join(blines[_proof_start_index(blines) :]).strip()
            # Check statement preserved + rest of file preserved + no new escapes + distinct proof
            reconstructed = extractor.replace(parent_src, theorem_name=thm, statement=p_stmt, proof=vb_proof)
            vb_clean = (
                b_stmt == p_stmt
                and reconstructed.strip() == vb_src.strip()
                and not ROCQ_ESCAPE_RE.search(vb_proof)
            )
            vb_distinct = _strip_comments_ws(vb_proof, lang="rocq") != _strip_comments_ws(p_proof, lang="rocq")
        except Exception:
            vb_clean = False

    if not (vb_ok and vb_clean and vb_distinct):
        rec = {
            **item,
            "status": "variant_b_failed",
            "variant_b_verified": vb_ok,
            "variant_b_clean": vb_clean,
            "variant_b_distinct": vb_distinct,
            "gen_meta": gen_meta,
            "gen_err": vb_err[:400],
        }
        _write_json(done_path, rec)
        return rec

    (cdir / "variant_a.v").write_text(parent_src, encoding="utf-8")
    (cdir / "variant_b.v").write_text(vb_src, encoding="utf-8")

    # Stage 2: Build masked real-commit inputs (child non-proof surface + variant proof; child proof hidden!)
    changed_a = extractor.replace(child_src, theorem_name=thm, statement=c_stmt, proof=p_proof)
    changed_b = extractor.replace(child_src, theorem_name=thm, statement=c_stmt, proof=vb_proof)
    changed_task_masked = extractor.replace(child_src, theorem_name=thm, statement=c_stmt, proof="Proof.\n  (* TODO: repair proof *)\nAdmitted.")
    syms = _changed_symbols(parent_src, changed_task_masked)

    # Stage 3: Paired blind repair on A and B
    side_results = {}
    for side, changed_src in (("A", changed_a), ("B", changed_b)):
        rdir = cdir / f"repair_{side}"
        rdir.mkdir(parents=True, exist_ok=True)
        (rdir / "changed.v").write_text(changed_src, encoding="utf-8")
        (rdir / "changed_task.v").write_text(changed_task_masked, encoding="utf-8")
        work_v = rdir / "repair_work.v"
        work_v.write_text(changed_src, encoding="utf-8")

        pre_ok, _ = _verify_rocq(work_v, coqc_args, rdir, timeout=60)
        if pre_ok:
            (rdir / "repaired.v").write_text(changed_src, encoding="utf-8")
            side_results[side] = {
                "pre_repair_success": True,
                "verified": True,
                "consistent": True,
                "ple": 0,
                "tokens": 0,
                "elapsed_seconds": 0.0,
            }
            continue

        rep_prompt = f"""You are repairing a Coq proof after a real repository commit.

Edit only `repair_work.v`.
Use only files in the current workspace. Do not inspect parent directories, git history, or any reference solution.

Commit context:
- repository: {item['repo']}
- target theorem: {thm}
- commit message: {item['subject']}
- changed symbols: {', '.join(syms[:12])}

Required public statement:
{c_stmt}

A public `changed_task.v` file is present showing the post-commit file surface with the target theorem's proof masked.

Rules:
- Repair the proof of `{thm}` in `repair_work.v` so the required public statement is proved exactly as written.
- Preserve all imports, definitions, and unrelated theorem statements from `changed_task.v` (if an extra standard-library tactic is needed, add a separate `Require Import` line).
- Do NOT weaken the statement, add assumptions, or use `Admitted`, `admit`, `Axiom`, `Parameter`, or `Abort`.
- Verify with:
  opam exec --switch=coq-8.18 -- coqc {coqc_str} repair_work.v

Stop after `repair_work.v` verifies."""

        rmeta = _run_codex(rep_prompt, rdir, rdir / "codex_repair", model=model, effort=effort, timeout=timeout)
        final_src = work_v.read_text(encoding="utf-8") if work_v.is_file() else ""
        (rdir / "repaired.v").write_text(final_src, encoding="utf-8")
        post_ok, post_err = _verify_rocq(work_v, coqc_args, rdir, timeout=60)
        consistent = False
        ple = None
        if post_ok:
            try:
                fblk = extractor.find(final_src, thm)
                flines = fblk.text.splitlines()
                f_stmt = "\n".join(flines[: _proof_start_index(flines)]).strip()
                f_proof = "\n".join(flines[_proof_start_index(flines) :]).strip()
                # No new escapes anywhere in final_src vs child_src
                no_new_escapes = (
                    len(ROCQ_ESCAPE_RE.findall(final_src)) <= len(ROCQ_ESCAPE_RE.findall(child_src))
                    and not ROCQ_ESCAPE_RE.search(f_proof)
                )
                consistent = (f_stmt == c_stmt) and no_new_escapes
                if consistent:
                    ple = _rocq_proof_ple(changed_src, final_src, thm, extractor)
            except Exception:
                consistent = False
        side_results[side] = {
            "pre_repair_success": False,
            "verified": post_ok,
            "consistent": consistent,
            "ple": ple,
            "tokens": rmeta["total_tokens"],
            "elapsed_seconds": rmeta["elapsed_seconds"],
            "exit_code": rmeta["exit_code"],
            "err": post_err[:300] if not post_ok else "",
        }

    # Pre-repair full_atomic_v2 features for zero-shot scoring (EXACT match with build_feature_views.py!)
    ev_dict = {"changed_symbols": syms, "edit": {"statement": c_stmt}}
    ma = {
        **rq2_labels._input_features(parent_src, event=ev_dict, theorem_name=thm),
        **bfv.count_rocq_v2_metrics(parent_src, changed_text=changed_a),
    }
    mb = {
        **rq2_labels._input_features(vb_src, event=ev_dict, theorem_name=thm),
        **bfv.count_rocq_v2_metrics(vb_src, changed_text=changed_b),
    }
    feats = {f"delta_{k}": float(ma.get(k, 0.0)) - float(mb.get(k, 0.0)) for k in sorted(set(ma) | set(mb))}

    rec = {
        **item,
        "status": "completed",
        "changed_symbols": syms,
        "side_a": side_results["A"],
        "side_b": side_results["B"],
        "features": feats,
    }
    _write_json(done_path, rec)
    return rec


# =============================================================================
# VERUS REAL-COMMIT EXECUTION
# =============================================================================

def _verify_verus(file_path: Path, extra_flags: list[str], verus_bin: str, timeout: int = 90) -> tuple[bool, str]:
    try:
        r = subprocess.run([verus_bin, *extra_flags, str(file_path)], capture_output=True, text=True, timeout=timeout)
        return r.returncode == 0, (r.stderr or r.stdout or "")[-1000:]
    except subprocess.TimeoutExpired:
        return False, "timeout"


def _verus_target_functions(parent_src: str, child_src: str) -> list[str]:
    """Identify functions whose lines overlap the diff between parent_src and child_src."""
    plines = parent_src.splitlines()
    sm = difflib.SequenceMatcher(None, plines, child_src.splitlines())
    changed_idx: set[int] = set()
    for tag, i1, i2, _, _ in sm.get_opcodes():
        if tag != "equal":
            changed_idx.update(range(max(0, i1 - 1), min(len(plines), i2 + 1)))
    fn_re = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:(?:open|closed|uninterp)\s+)?(?:(?:proof|spec|exec)\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b")
    fn_starts: list[tuple[int, str]] = []
    for idx, ln in enumerate(plines):
        m = fn_re.match(ln)
        if m:
            fn_starts.append((idx, m.group(1)))
    hit: list[str] = []
    for i, (s, name) in enumerate(fn_starts):
        e = fn_starts[i + 1][0] if i + 1 < len(fn_starts) else len(plines)
        if any(s <= c < e for c in changed_idx):
            if name not in hit and name != "main":
                hit.append(name)
    return hit


def _mask_verus_proof_lines(parent_src: str, child_src: str) -> str:
    """Create a public post-commit task view keeping non-proof child changes while masking child proof-only additions."""
    from proofgauge_verus.analysis.repair_features import (
        _analyze_verus_line_contexts,
        _is_proof_scaffold_repair_line,
        _strip_comments_and_strings_preserving_lines,
    )
    clines = child_src.splitlines()
    plines = parent_src.splitlines()
    cleaned = _strip_comments_and_strings_preserving_lines(child_src)
    _, contract_lines, proof_lines = _analyze_verus_line_contexts(child_src)
    sm = difflib.SequenceMatcher(None, plines, clines)
    out: list[str] = []
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == "equal":
            out.extend(clines[j1:j2])
        else:
            for j in range(j1, j2):
                line_no = j + 1
                stripped = cleaned[j].strip() if j < len(cleaned) else ""
                if line_no not in contract_lines and (
                    line_no in proof_lines or (stripped and _is_proof_scaffold_repair_line(stripped))
                ):
                    continue
                out.append(clines[j])
    return "\n".join(out) + "\n"


def _three_way_merge(base: str, ours: str, theirs: str) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        fb, fo, ft = tdp / "base.rs", tdp / "ours.rs", tdp / "theirs.rs"
        fb.write_text(base, encoding="utf-8")
        fo.write_text(ours, encoding="utf-8")
        ft.write_text(theirs, encoding="utf-8")
        r = subprocess.run(["git", "merge-file", "-p", str(fo), str(fb), str(ft)], capture_output=True, text=True)
        return r.returncode == 0, r.stdout


def _process_verus_commit(
    item: dict[str, Any],
    *,
    out_dir: Path,
    verus_repo: Path,
    verus_bin: str,
    model: str,
    effort: str,
    timeout: int,
) -> dict[str, Any]:
    cid = item["commit_id"]
    cdir = out_dir / "verus" / cid
    done_path = cdir / "record.json"
    if done_path.is_file():
        return _read_json(done_path)

    cdir.mkdir(parents=True, exist_ok=True)
    parent_src = _git_show(verus_repo, f"{item['sha']}^:{item['rel_path']}")
    child_src = _git_show(verus_repo, f"{item['sha']}:{item['rel_path']}")
    extra_flags = list(item.get("extra_flags") or [])
    target_fns = _verus_target_functions(parent_src, child_src)

    (cdir / "parent.rs").write_text(parent_src, encoding="utf-8")
    (cdir / "child.rs").write_text(child_src, encoding="utf-8")

    # Stage 1: Blind Variant B generation on parent_src ONLY (reuse already-generated variant_b.rs if present)
    gen_dir = cdir / "stage1_gen"
    gen_dir.mkdir(parents=True, exist_ok=True)
    vb_file = gen_dir / "variant_b.rs"
    flags_str = " ".join(extra_flags)
    if vb_file.is_file() and _strip_comments_ws(vb_file.read_text(encoding="utf-8"), lang="verus") != _strip_comments_ws(parent_src, lang="verus"):
        gen_meta = {"reused_stage1": True}
    else:
        vb_file.write_text(parent_src, encoding="utf-8")
        fn_hint = f"Focus on rewriting the proofs of: {', '.join(target_fns[:5])}." if target_fns else "Rewrite the proof blocks/assertions in the main verified functions."
        gen_prompt = f"""You are generating an alternative, structurally distinct Verus proof in `variant_b.rs`.

{fn_hint}

Rules:
- Preserve ALL function signatures, `requires`/`ensures`/`recommends` specifications, struct/enum/spec definitions, and executable Rust behavior identically.
- Change ONLY proof blocks, assertions, intermediate lemmas/calls, loop invariants, reveals, or proof steps to produce a genuinely different proof strategy (not just whitespace/comments).
- Do NOT introduce any new `admit()`, `assume(...)`, or `#[verifier::external_body]`.
- Verify with:
  {verus_bin} {flags_str} variant_b.rs

Stop once `variant_b.rs` verifies with 0 errors."""
        gen_meta = _run_codex(gen_prompt, gen_dir, gen_dir / "codex_gen", model=model, effort=effort, timeout=timeout, add_dirs=[Path(verus_bin).parent])

    vb_src = vb_file.read_text(encoding="utf-8") if vb_file.is_file() else ""
    vb_ok, vb_err = _verify_verus(vb_file, extra_flags, verus_bin, timeout=90)
    vb_clean = False
    vb_distinct = False
    if vb_ok:
        no_new_esc = len(VERUS_ESCAPE_RE.findall(vb_src)) <= len(VERUS_ESCAPE_RE.findall(parent_src))
        diff_m = compute_repair_diff_burden(parent_src, vb_src)
        ple_diff = int(diff_m.get("proof_adaptation_changed_lines") or 0)
        contract_diff = int(diff_m.get("contract_changed_lines") or 0)
        vb_clean = no_new_esc and contract_diff == 0
        vb_distinct = ple_diff >= 2 and _strip_comments_ws(vb_src, lang="verus") != _strip_comments_ws(parent_src, lang="verus")

    if not (vb_ok and vb_clean and vb_distinct):
        rec = {
            **item,
            "status": "variant_b_failed",
            "variant_b_verified": vb_ok,
            "variant_b_clean": vb_clean,
            "variant_b_distinct": vb_distinct,
            "gen_meta": gen_meta,
            "gen_err": vb_err[:400],
        }
        _write_json(done_path, rec)
        return rec

    (cdir / "variant_a.rs").write_text(parent_src, encoding="utf-8")
    (cdir / "variant_b.rs").write_text(vb_src, encoding="utf-8")

    # Stage 2: Masked real-commit evolution surface (zero child proof additions leaked!)
    changed_task = _mask_verus_proof_lines(parent_src, child_src)
    syms = _changed_symbols(parent_src, changed_task)
    auditor = RepairConsistencyAuditor()

    # Stage 3: Paired blind repair on A and B
    side_results = {}
    for side, var_src in (("A", parent_src), ("B", vb_src)):
        rdir = cdir / f"repair_{side}"
        rdir.mkdir(parents=True, exist_ok=True)
        (rdir / "input_variant.rs").write_text(var_src, encoding="utf-8")
        (rdir / "changed_task.rs").write_text(changed_task, encoding="utf-8")
        merged_ok, merged_src = _three_way_merge(parent_src, var_src, changed_task)
        start_src = merged_src if merged_ok else var_src
        (rdir / "changed_variant.rs").write_text(start_src, encoding="utf-8")
        work_rs = rdir / "task.rs"
        work_rs.write_text(start_src, encoding="utf-8")

        pre_ok = False
        if merged_ok:
            ok_chk, _ = _verify_verus(work_rs, extra_flags, verus_bin, timeout=90)
            if ok_chk:
                ca = auditor.audit(
                    result={"verified": True, "code_changed": True},
                    event_json={"task": cid, "change_type": "real-commit", "description": item["subject"]},
                    base_task=parent_src,
                    changed_task=changed_task,
                    input_variant=var_src,
                    final_content=start_src,
                )
                pre_ok = bool(ca.passed)

        if pre_ok:
            (rdir / "final.rs").write_text(start_src, encoding="utf-8")
            side_results[side] = {
                "pre_repair_success": True,
                "verified": True,
                "consistent": True,
                "ple": 0,
                "tokens": 0,
                "elapsed_seconds": 0.0,
            }
            continue

        rep_prompt = f"""You are repairing a Verus proof in `task.rs` after a real repository commit.

Use ONLY files in the current workspace. Do NOT inspect parent directories, git history, or any reference solution.

Commit context:
- repository: {item['repo']}
- commit message: {item['subject']}
- changed symbols: {', '.join(syms[:12])}

`changed_task.rs` shows the post-commit specification and executable code (with future proof lines removed).
`task.rs` starts from the pre-commit proof variant{' with the non-proof changes pre-merged' if merged_ok else ''}.

Rules:
- Apply and preserve ALL non-proof specification, type, and executable changes from `changed_task.rs`.
- Repair the proof in `task.rs` so it verifies cleanly while keeping proof changes minimal and local.
- Do NOT weaken specifications or introduce any new `admit()`, `assume(...)`, or `#[verifier::external_body]`.
- Verify with:
  {verus_bin} {flags_str} task.rs

Stop once `task.rs` verifies with 0 errors."""

        rmeta = _run_codex(rep_prompt, rdir, rdir / "codex_repair", model=model, effort=effort, timeout=timeout, add_dirs=[Path(verus_bin).parent])
        final_src = work_rs.read_text(encoding="utf-8") if work_rs.is_file() else ""
        (rdir / "final.rs").write_text(final_src, encoding="utf-8")
        post_ok, post_err = _verify_verus(work_rs, extra_flags, verus_bin, timeout=90)
        consistent = False
        ple = None
        if post_ok:
            no_new_esc = len(VERUS_ESCAPE_RE.findall(final_src)) <= len(VERUS_ESCAPE_RE.findall(child_src))
            ca = auditor.audit(
                result={"verified": True, "code_changed": True},
                event_json={"task": cid, "change_type": "real-commit", "description": item["subject"]},
                base_task=parent_src,
                changed_task=changed_task,
                input_variant=var_src,
                final_content=final_src,
            )
            consistent = bool(ca.passed) and no_new_esc
            if consistent:
                bm = compute_repair_diff_burden(start_src, final_src)
                ple = int(bm.get("proof_adaptation_changed_lines") or 0)
        side_results[side] = {
            "pre_repair_success": False,
            "verified": post_ok,
            "consistent": consistent,
            "ple": ple,
            "tokens": rmeta["total_tokens"],
            "elapsed_seconds": rmeta["elapsed_seconds"],
            "exit_code": rmeta["exit_code"],
            "err": post_err[:300] if not post_ok else "",
        }

    # Exact 48 pre-repair Verus features via extract_atomic_features (identical to full_v1!)
    event_patch = "\n".join(difflib.unified_diff(parent_src.splitlines(), changed_task.splitlines(), fromfile="parent.rs", tofile="changed_task.rs", lineterm=""))
    ev_json = {
        "task": cid,
        "change_type": "real-commit",
        "description": item["subject"],
        "affected_functions": target_fns,
        "changed_symbols": syms,
    }
    fa = extract_atomic_features(parent_src, event_json=ev_json, event_patch=event_patch)
    fb = extract_atomic_features(vb_src, event_json=ev_json, event_patch=event_patch)
    feats = {
        f"delta_{k}": float(fa.get(k) or 0.0) - float(fb.get(k) or 0.0)
        for k in sorted(set(fa) | set(fb))
    }

    rec = {
        **item,
        "status": "completed",
        "target_fns": target_fns,
        "changed_symbols": syms,
        "side_a": side_results["A"],
        "side_b": side_results["B"],
        "features": feats,
    }
    _write_json(done_path, rec)
    return rec


# =============================================================================
# ZERO-SHOT FROZEN SELECTOR EVALUATION
# =============================================================================

def _refresh_rocq_features(rec: dict[str, Any], *, out_dir: Path) -> dict[str, Any]:
    """Deterministically recompute canonical full_atomic_v2 Rocq features from archived commit files."""
    if rec.get("status") != "completed":
        return rec
    cdir = out_dir / "rocq" / rec["commit_id"]
    va = (cdir / "variant_a.v").read_text(encoding="utf-8")
    vb = (cdir / "variant_b.v").read_text(encoding="utf-8")
    ca = (cdir / "repair_A/changed.v").read_text(encoding="utf-8")
    cb = (cdir / "repair_B/changed.v").read_text(encoding="utf-8")
    thm = rec["theorem_name"]
    extractor = TheoremBlockExtractor()
    cblk = extractor.find(ca, thm)
    clines = cblk.text.splitlines()
    c_stmt = "\n".join(clines[: _proof_start_index(clines)]).strip()
    ev_dict = {"changed_symbols": rec.get("changed_symbols", []), "edit": {"statement": c_stmt}}
    ma = {
        **rq2_labels._input_features(va, event=ev_dict, theorem_name=thm),
        **bfv.count_rocq_v2_metrics(va, changed_text=ca),
    }
    mb = {
        **rq2_labels._input_features(vb, event=ev_dict, theorem_name=thm),
        **bfv.count_rocq_v2_metrics(vb, changed_text=cb),
    }
    rec["features"] = {
        f"delta_{k}": float(ma.get(k, 0.0)) - float(mb.get(k, 0.0))
        for k in sorted(set(ma) | set(mb))
    }
    _write_json(cdir / "record.json", rec)
    return rec


def evaluate_transfer(records: list[dict[str, Any]], *, arm: str, seed: int = 20260627) -> dict[str, Any]:
    """Train exact Table II/III unified primary model on controlled full_v1 ONLY, score real commits zero-shot."""
    ds = _read_json(REPO / f"data/frozen/paper-results/features/features_{arm}.json")
    view = "full_atomic_v2"
    model_name = "prob_random_forest"
    feat_cols = list(ds["feature_views"][view])
    suite = {m.name: m for m in emc.model_suite(seed)}
    pipe = emc.build_pipeline(suite[model_name])

    # Fit on FULL controlled full_v1 dataset with reversed-pair augmentation and sqrt-gap weights
    train_rows = ds["rows"]
    X_pos, _ = emc.contrastive_matrix(train_rows, feat_cols)
    y_pos = np.asarray([int(r["label_a_better"]) for r in train_rows], dtype=int)
    w_pos = np.asarray([np.sqrt(abs(float(r["label_score_a"]) - float(r["label_score_b"]))) for r in train_rows], dtype=float)
    X_train = np.vstack([X_pos, -X_pos])
    y_train = np.concatenate([y_pos, 1 - y_pos])
    w_train = np.concatenate([w_pos, w_pos])

    # Fit with sample weights on final estimator
    step_name = pipe.steps[-1][0]
    pipe.fit(X_train, y_train, **{f"{step_name}__sample_weight": w_train})

    funnel = {
        "mined_commits": len(records),
        "variant_b_verified_distinct": 0,
        "both_repaired_consistent": 0,
        "strict_non_tie": 0,
        "failure_aware_non_tie": 0,
    }
    strict_rows = []
    fa_rows = []
    for r in records:
        if r.get("status") != "completed":
            continue
        funnel["variant_b_verified_distinct"] += 1
        sa, sb = r["side_a"], r["side_b"]
        a_ok = bool(sa.get("verified")) and bool(sa.get("consistent")) and sa.get("ple") is not None
        b_ok = bool(sb.get("verified")) and bool(sb.get("consistent")) and sb.get("ple") is not None
        feats = r.get("features") or {}
        x_row = np.asarray([[float(feats.get(c, 0.0)) for c in feat_cols]], dtype=float)
        prob_a = float(pipe.predict_proba(x_row)[0, 1])
        pred_a = int(prob_a >= 0.5)

        if a_ok and b_ok:
            funnel["both_repaired_consistent"] += 1
            ca, cb = float(sa["ple"]), float(sb["ple"])
            if ca != cb:
                funnel["strict_non_tie"] += 1
                true_a = int(ca < cb)
                strict_rows.append({
                    "commit_id": r["commit_id"], "repo": r["repo"], "sha": r["sha"],
                    "ple_a": ca, "ple_b": cb, "true_a_better": true_a,
                    "prob_a": prob_a, "pred_a_better": pred_a, "correct": int(pred_a == true_a),
                })
                fa_rows.append(strict_rows[-1])
        elif a_ok != b_ok:
            funnel["failure_aware_non_tie"] += 1
            true_a = 1 if a_ok else 0
            fa_rows.append({
                "commit_id": r["commit_id"], "repo": r["repo"], "sha": r["sha"],
                "ple_a": sa.get("ple"), "ple_b": sb.get("ple"), "true_a_better": true_a,
                "prob_a": prob_a, "pred_a_better": pred_a, "correct": int(pred_a == true_a),
            })

    def _score(rows: list[dict[str, Any]], with_regret: bool = False) -> dict[str, Any]:
        if not rows:
            return {"rows": 0, "correct": 0, "accuracy": None, "auc": None}
        y = [r["true_a_better"] for r in rows]
        p = [r["prob_a"] for r in rows]
        corr = sum(r["correct"] for r in rows)
        auc = float(roc_auc_score(y, p)) if len(set(y)) == 2 else None
        out = {"rows": len(rows), "correct": corr, "accuracy": corr / len(rows), "auc": auc}
        if with_regret:
            rand = sum((r["ple_a"] + r["ple_b"]) / 2.0 for r in rows)
            orac = sum(min(r["ple_a"], r["ple_b"]) for r in rows)
            sel = sum(r["ple_a"] if r["pred_a_better"] == 1 else r["ple_b"] for r in rows)
            out["regret_recovery"] = (rand - sel) / (rand - orac) if (rand - orac) > 0 else None
        return out

    return {
        "arm": arm,
        "view": view,
        "model": model_name,
        "funnel": funnel,
        "strict": _score(strict_rows, with_regret=True),
        "failure_aware": _score(fa_rows, with_regret=False),
        "strict_rows": strict_rows,
        "failure_aware_rows": fa_rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--arm", choices=["verus", "rocq", "both"], default="both")
    parser.add_argument("--work-root", type=Path, required=True)
    parser.add_argument("--coqstoq-root", type=Path, default=Path.home() / "CoqStoq")
    parser.add_argument("--rocq-ws-root", type=Path, default=Path.home() / "ProofGAUGE/runs/coqstoq_pool_v1/workspace")
    parser.add_argument("--verus-bin", default=str(Path.home() / "tools/verus-x86-linux/verus"))
    parser.add_argument("--model", default="gpt-6.1-terra")
    parser.add_argument("--effort", default="high")
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--limit", type=int, default=40)
    parser.add_argument("--parallel", type=int, default=8)
    parser.add_argument("--rescore-only", action="store_true", help="Refresh features from archived commit files and rescore without invoking repair agents.")
    args = parser.parse_args()

    arms = ["verus", "rocq"] if args.arm == "both" else [args.arm]
    summary: dict[str, Any] = {}
    for arm in arms:
        mined_path = args.work_root / f"mined_{arm}.json"
        mined = _read_json(mined_path)
        commits = mined["commits"]
        # Prioritize commits that broke parent proof first (for Rocq), balanced across repos
        if arm == "rocq":
            commits = sorted(commits, key=lambda c: (not bool(c.get("broke_parent_proof")), c["repo"], c["commit_id"]))
        commits = commits[: args.limit]
        recs: list[dict[str, Any]] = []
        if args.rescore_only:
            for c in commits:
                done_path = args.work_root / "runs" / arm / c["commit_id"] / "record.json"
                if done_path.is_file():
                    rec = _read_json(done_path)
                    if arm == "rocq":
                        rec = _refresh_rocq_features(rec, out_dir=args.work_root / "runs")
                    recs.append(rec)
        else:
            print(f"[{arm.upper()}] Processing {len(commits)} mined real commits (parallel={args.parallel})...", flush=True)
            with ThreadPoolExecutor(max_workers=args.parallel) as ex:
                if arm == "rocq":
                    futs = [
                        ex.submit(
                            _process_rocq_commit, c,
                            out_dir=args.work_root / "runs",
                            coqstoq_root=args.coqstoq_root,
                            ws_root=args.rocq_ws_root,
                            model=args.model, effort=args.effort, timeout=args.timeout,
                        )
                        for c in commits
                    ]
                else:
                    futs = [
                        ex.submit(
                            _process_verus_commit, c,
                            out_dir=args.work_root / "runs",
                            verus_repo=args.work_root / "repos/verus",
                            verus_bin=args.verus_bin,
                            model=args.model, effort=args.effort, timeout=args.timeout,
                        )
                        for c in commits
                    ]
                for fut in as_completed(futs):
                    rec = fut.result()
                    recs.append(rec)
                    print(f"  [{arm}] {len(recs)}/{len(commits)} {rec['commit_id']} -> {rec.get('status')}", flush=True)
        ev = evaluate_transfer(recs, arm=arm)
        ev["mining_funnel"] = mined["funnel"]
        summary[arm] = ev
        print(f"[{arm.upper()} SUMMARY] {json.dumps({k: v for k, v in ev.items() if k not in ('strict_rows', 'failure_aware_rows')}, indent=2)}", flush=True)

    if "verus" in summary and "rocq" in summary:
        s_rows = summary["verus"]["strict_rows"] + summary["rocq"]["strict_rows"]
        fa_rows = summary["verus"]["failure_aware_rows"] + summary["rocq"]["failure_aware_rows"]
        s_corr = sum(r["correct"] for r in s_rows)
        fa_corr = sum(r["correct"] for r in fa_rows)
        rand = sum((r["ple_a"] + r["ple_b"]) / 2.0 for r in s_rows)
        orac = sum(min(r["ple_a"], r["ple_b"]) for r in s_rows)
        sel = sum(r["ple_a"] if r["pred_a_better"] == 1 else r["ple_b"] for r in s_rows)
        summary["combined"] = {
            "strict": {
                "rows": len(s_rows),
                "correct": s_corr,
                "accuracy": (s_corr / len(s_rows)) if s_rows else None,
                "regret_recovery": ((rand - sel) / (rand - orac)) if (rand - orac) > 0 else None,
            },
            "failure_aware": {
                "rows": len(fa_rows),
                "correct": fa_corr,
                "accuracy": (fa_corr / len(fa_rows)) if fa_rows else None,
            },
        }
        print(f"[COMBINED SUMMARY] {json.dumps(summary['combined'], indent=2)}", flush=True)

    _write_json(args.work_root / "real_commit_transfer_summary.json", summary)


if __name__ == "__main__":
    main()
