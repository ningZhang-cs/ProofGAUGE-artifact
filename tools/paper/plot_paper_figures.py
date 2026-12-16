#!/usr/bin/env python3
"""Unified, reproducible ICSE figure suite for ProofGAUGE (Figs. 3-8).

Reads exclusively from data/frozen/paper-results/ and renders Figs. 3-8
using a cohesive Arial/Helvetica + Steel-Blue/Terracotta visual system.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, Normalize
import numpy as np

REPO = Path(__file__).resolve().parents[2]
FROZEN = REPO / "data/frozen/paper-results"

# Unified ICSE Visual Design Tokens (harmonized with Figs. 1 & 2)
C_VERUS = "#235A8C"       # Deep Steel Blue
C_VERUS_LT = "#C8DDF0"    # Soft Steel Tint
C_ROCQ = "#C05237"        # Warm Terracotta
C_ROCQ_LT = "#F1D1C7"     # Soft Terracotta Tint
C_INK = "#1E293B"         # Primary dark slate ink
C_MUTED = "#475569"       # Secondary axis/tick ink
C_SPINE = "#64748B"       # Clean axis spine
C_GRID = "#E6ECF1"        # Subtle background grid/track
C_CONN = "#CBD5E1"        # Dumbbell connector
C_REF = "#64748B"         # Reference dashed line

BASE_RC = {
    "font.family": "sans-serif",
    "font.sans-serif": ["Arial", "Helvetica", "DejaVu Sans"],
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.edgecolor": C_SPINE,
    "axes.linewidth": 0.72,
    "axes.labelcolor": C_INK,
    "text.color": C_INK,
    "xtick.color": C_MUTED,
    "ytick.color": C_INK,
    "xtick.major.width": 0.65,
    "ytick.major.width": 0.65,
    "xtick.major.size": 2.8,
    "ytick.major.size": 2.8,
}


def style_ax(ax, *, hide_y_ticks: bool = False, grid_axis: str = "x") -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    if grid_axis:
        ax.grid(axis=grid_axis, color=C_GRID, linewidth=0.58, zorder=0)
    if hide_y_ticks:
        ax.tick_params(axis="y", length=0, pad=3.5)


def save(fig: plt.Figure, out_dir: Path, stem: str, *, also_png: bool = True) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    exts = ("pdf", "png") if also_png else ("pdf",)
    for ext in exts:
        fig.savefig(out_dir / f"{stem}.{ext}", dpi=300, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)


def plot_fig3(out_dir: Path, *, also_png: bool = True) -> None:
    arm_data = {}
    for arm in ("verus", "rocq"):
        rows = json.loads((FROZEN / f"features/features_{arm}.json").read_text())["rows"]
        ratios = np.sort([
            abs(math.log1p(float(r["label_score_a"])) - math.log1p(float(r["label_score_b"])))
            for r in rows
        ])
        by_fam = defaultdict(list)
        for r in rows:
            a, b = float(r["label_score_a"]), float(r["label_score_b"])
            by_fam[r["event_type"]].append((min(a, b), max(a, b)))
        arm_data[arm] = {"n": len(rows), "ratios": ratios, "by_fam": by_fam}

    fams = [
        ("boundary-case-support", "Boundary"),
        ("contract-evolution", "Contract"),
        ("exec-behavior-evolution", "Behavior"),
        ("representation-refactoring", "Repr."),
    ]

    with plt.rc_context({**BASE_RC, "font.size": 7.6}):
        fig = plt.figure(figsize=(7.35, 1.80))
        gs = fig.add_gridspec(1, 2, width_ratios=[1.02, 1.18], wspace=0.34)
        ax1 = fig.add_subplot(gs[0])
        ax2 = fig.add_subplot(gs[1])

        style_ax(ax1, grid_axis="both")
        x_max = 3.2
        for arm, col in (("verus", C_VERUS), ("rocq", C_ROCQ)):
            r = arm_data[arm]["ratios"]
            xs = np.concatenate([[0.0], r, [x_max]])
            ys = np.concatenate([[1.0], 1.0 - np.arange(len(r)) / len(r), [0.0]])
            mask = xs <= x_max
            xs_c = np.concatenate([xs[mask], [x_max]])
            ys_c = np.concatenate([ys[mask], [float(np.mean(r >= x_max))]])
            ax1.step(xs_c, ys_c, where="post", color=col, linewidth=1.65, zorder=4)
            ax1.fill_between(xs_c, 0, ys_c, step="post", color=col, alpha=0.07, zorder=2)

        med_v = float(np.median(arm_data["verus"]["ratios"]))
        med_r = float(np.median(arm_data["rocq"]["ratios"]))
        max_ratio = max(
            float(arm_data["verus"]["ratios"][-1]),
            float(arm_data["rocq"]["ratios"][-1]),
        )
        ax1.vlines(med_v, 0, 0.5, color=C_VERUS, linestyle="--", linewidth=0.9, alpha=0.85, zorder=3)
        ax1.vlines(med_r, 0, 0.5, color=C_ROCQ, linestyle="--", linewidth=0.9, alpha=0.85, zorder=3)
        ax1.scatter([med_v, med_r], [0.5, 0.5], s=18, color=[C_VERUS, C_ROCQ],
                    edgecolors="white", linewidths=0.7, zorder=5)

        ax1.annotate(
            f"Verus median {med_v:.2f}",
            xy=(med_v, 0.50), xytext=(1.12, 0.67),
            fontsize=6.9, fontweight="bold", color=C_VERUS,
            arrowprops=dict(arrowstyle="-", color=C_VERUS, lw=0.75, shrinkA=2, shrinkB=3,
                            connectionstyle="arc3,rad=0.14"),
        )
        ax1.annotate(
            f"Rocq median {med_r:.2f}",
            xy=(med_r, 0.50), xytext=(1.12, 0.45),
            fontsize=6.9, fontweight="bold", color=C_ROCQ,
            arrowprops=dict(arrowstyle="-", color=C_ROCQ, lw=0.75, shrinkA=2, shrinkB=3,
                            connectionstyle="arc3,rad=-0.10"),
        )
        ax1.text(3.16, 0.055, f"tail to {max_ratio:.1f}", ha="right", va="bottom",
                 fontsize=6.3, color=C_MUTED, style="italic")

        ax1.set_xlim(0.0, x_max)
        ax1.set_ylim(0.0, 1.03)
        ax1.set_xticks([0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0])
        ax1.set_yticks([0.0, 0.25, 0.50, 0.75, 1.00])
        ax1.set_yticklabels(["0", "0.25", "0.50", "0.75", "1.00"])
        ax1.set_xlabel("Log repair-cost ratio", fontsize=7.6, labelpad=3)
        ax1.set_ylabel("Fraction of primary comparisons", fontsize=7.6, labelpad=3)
        ax1.set_title("(a)  Repair-cost ratio distribution", loc="left", fontsize=8.3,
                      fontweight="bold", pad=6)

        style_ax(ax2, hide_y_ticks=True, grid_axis="x")
        y_base = np.arange(len(fams))[::-1]
        h = 0.30
        gap = 0.175

        for yi, (fk, _) in zip(y_base, fams):
            v_pairs = arm_data["verus"]["by_fam"][fk]
            v_lo = float(np.mean([p[0] for p in v_pairs]))
            v_hi = float(np.mean([p[1] for p in v_pairs]))
            v_d = v_hi - v_lo
            ax2.barh(yi + gap, v_lo, height=h, color=C_VERUS_LT, edgecolor="none", zorder=3)
            ax2.barh(yi + gap, v_d, left=v_lo, height=h, color=C_VERUS, edgecolor="none", zorder=3)
            ax2.text(v_hi + 0.45, yi + gap, f"+{v_d:.1f}", va="center", ha="left",
                     fontsize=6.9, fontweight="bold", color=C_VERUS)

            r_pairs = arm_data["rocq"]["by_fam"][fk]
            r_lo = float(np.mean([p[0] for p in r_pairs]))
            r_hi = float(np.mean([p[1] for p in r_pairs]))
            r_d = r_hi - r_lo
            ax2.barh(yi - gap, r_lo, height=h, color=C_ROCQ_LT, edgecolor="none", zorder=3)
            ax2.barh(yi - gap, r_d, left=r_lo, height=h, color=C_ROCQ, edgecolor="none", zorder=3)
            ax2.text(r_hi + 0.45, yi - gap, f"+{r_d:.1f}", va="center", ha="left",
                     fontsize=6.9, fontweight="bold", color=C_ROCQ)

        ax2.set_yticks(y_base)
        ax2.set_yticklabels([lbl for _, lbl in fams], fontsize=7.5)
        ax2.set_xlim(0, 29.2)
        ax2.set_xticks([0, 5, 10, 15, 20, 25])
        ax2.set_ylim(-0.55, 3.60)
        ax2.set_xlabel("Mean PLE (lines)", fontsize=7.6, labelpad=3)
        ax2.set_title("(b)  Mean PLE by event family", loc="left", fontsize=8.3,
                      fontweight="bold", pad=6)

        p_lo = mpatches.Patch(facecolor="#CBD5E1", edgecolor="none", label="Lower-cost")
        p_hi = mpatches.Patch(facecolor="#475569", edgecolor="none", label="+Δ higher-cost")
        ax2.legend(handles=[p_lo, p_hi], loc="upper right", bbox_to_anchor=(1.0, 0.96),
                   frameon=True, facecolor="white", edgecolor="#E2E8F0", framealpha=0.96,
                   fontsize=6.3, handlelength=1.05, handleheight=0.7,
                   borderpad=0.35, labelspacing=0.25)

        h_v = plt.Line2D([], [], color=C_VERUS, linewidth=2.2, label=f"Verus (n = {arm_data['verus']['n']})")
        h_r = plt.Line2D([], [], color=C_ROCQ, linewidth=2.2, label=f"Rocq (n = {arm_data['rocq']['n']})")
        fig.legend(handles=[h_v, h_r], loc="upper center", bbox_to_anchor=(0.50, 1.095),
                   ncol=2, frameon=False, fontsize=7.8, handlelength=1.6, columnspacing=1.8)

        save(fig, out_dir, "fig_cost_variance", also_png=also_png)


def plot_fig4(out_dir: Path, *, also_png: bool = True) -> None:
    cs = json.loads((FROZEN / "cost-sensitivity/summary.json").read_text())["datasets"]
    v_sch = cs["verus_unified"]["schemes"]
    r_sch = cs["rocq_complete240"]["schemes"]

    schemes = [
        ("survival", "Failure-aware\n(primary PLE)"),
        ("pareto_artifact", "Artifact costs\n(Pareto)"),
        ("pareto_artifact_plus_runtime", "Artifact +\ntime / tokens"),
    ]

    with plt.rc_context({**BASE_RC, "font.size": 7.2}):
        fig, ax = plt.subplots(figsize=(3.65, 1.36))
        style_ax(ax, hide_y_ticks=True, grid_axis="")
        for gx in (0.60, 0.70):
            ax.axvline(gx, color=C_GRID, linewidth=0.58, zorder=0)
        y = np.arange(len(schemes))[::-1]
        for yi in y:
            ax.axhline(yi, color=C_GRID, linewidth=0.75, zorder=0)
        ax.axvline(0.50, color=C_REF, linestyle="--", linewidth=0.9, zorder=1)
        ax.text(0.505, 2.50, "Random", ha="left", va="bottom",
                fontsize=6.3, color=C_MUTED, style="italic")

        off = 0.145
        for yi, (sk, _) in zip(y, schemes):
            va = float(v_sch[sk]["task_heldout_auc"])
            vlo, vhi = [float(x) for x in v_sch[sk]["fold_auc_ci95"]]
            ax.plot([vlo, vhi], [yi + off, yi + off], color=C_VERUS, linewidth=1.35, zorder=3)
            ax.plot([vlo, vlo], [yi + off - 0.045, yi + off + 0.045], color=C_VERUS, linewidth=1.0, zorder=3)
            ax.plot([vhi, vhi], [yi + off - 0.045, yi + off + 0.045], color=C_VERUS, linewidth=1.0, zorder=3)
            ax.scatter([va], [yi + off], s=32, color=C_VERUS, edgecolors="white",
                       linewidths=0.75, marker="o", zorder=5)
            ax.text(vhi + 0.009, yi + off, f"{va:.2f}", va="center", ha="left",
                    fontsize=6.8, fontweight="bold", color=C_VERUS)

            ra = float(r_sch[sk]["task_heldout_auc"])
            rlo, rhi = [float(x) for x in r_sch[sk]["fold_auc_ci95"]]
            ax.plot([rlo, rhi], [yi - off, yi - off], color=C_ROCQ, linewidth=1.35, zorder=3)
            ax.plot([rlo, rlo], [yi - off - 0.045, yi - off + 0.045], color=C_ROCQ, linewidth=1.0, zorder=3)
            ax.plot([rhi, rhi], [yi - off - 0.045, yi - off + 0.045], color=C_ROCQ, linewidth=1.0, zorder=3)
            ax.scatter([ra], [yi - off], s=28, color=C_ROCQ, edgecolors="white",
                       linewidths=0.75, marker="s", zorder=5)
            ax.text(rhi + 0.009, yi - off, f"{ra:.2f}", va="center", ha="left",
                    fontsize=6.8, fontweight="bold", color=C_ROCQ)

        ax.set_yticks(y)
        ax.set_yticklabels([lbl for _, lbl in schemes], fontsize=6.9)
        ax.set_ylim(-0.48, 2.68)
        ax.set_xlim(0.455, 0.785)
        ax.set_xticks([0.50, 0.60, 0.70])
        ax.set_xlabel("Task-held-out AUC (95% fold CI)", fontsize=7.3, labelpad=2.5)

        h_v = plt.Line2D([], [], marker="o", linestyle="-", markersize=4.8, linewidth=1.2,
                         color=C_VERUS, markerfacecolor=C_VERUS, markeredgecolor="white",
                         markeredgewidth=0.5, label="Verus")
        h_r = plt.Line2D([], [], marker="s", linestyle="-", markersize=4.5, linewidth=1.2,
                         color=C_ROCQ, markerfacecolor=C_ROCQ, markeredgecolor="white",
                         markeredgewidth=0.5, label="Rocq")
        fig.legend(handles=[h_v, h_r], loc="upper center", bbox_to_anchor=(0.58, 1.07),
                   ncol=2, frameon=False, fontsize=7.2, handletextpad=0.35, columnspacing=1.4)

        save(fig, out_dir, "fig_repair_cost_sensitivity", also_png=also_png)


def plot_fig5(out_dir: Path, *, also_png: bool = False) -> None:
    rep = json.loads((FROZEN / "repeated-repair/repeated_repair_summary.json").read_text())["arms"]
    metrics = [("ple", "PLE"), ("seconds", "Time"), ("tokens", "Tokens")]

    with plt.rc_context({**BASE_RC, "font.size": 7.1}):
        fig, axes = plt.subplots(1, 2, figsize=(3.88, 1.28), sharey=True,
                                 gridspec_kw={"wspace": 0.14})
        x = np.arange(len(metrics))
        w = 0.295
        gap = 0.055

        panels = [
            (axes[0], "winner_agreement", "(a) Original vs. reruns"),
            (axes[1], "rerun_vs_rerun_agreement", "(b) Rerun vs. rerun"),
        ]
        for idx, (ax, field, title) in enumerate(panels):
            style_ax(ax, grid_axis="")
            for gy in (0.75, 1.00):
                ax.axhline(gy, color=C_GRID, linewidth=0.58, zorder=0)
            ax.axhline(0.50, color=C_REF, linestyle="--", linewidth=0.85, zorder=1)
            v_vals = [float(rep["verus"]["metrics"][k][field]) for k, _ in metrics]
            r_vals = [float(rep["rocq"]["metrics"][k][field]) for k, _ in metrics]

            ax.bar(x - w / 2 - gap / 2, v_vals, width=w, color=C_VERUS, edgecolor="none", zorder=3)
            ax.bar(x + w / 2 + gap / 2, r_vals, width=w, color=C_ROCQ, edgecolor="none", zorder=3)

            for xi, vv, rv in zip(x, v_vals, r_vals):
                ax.text(xi - w / 2 - gap / 2, vv + 0.018, f"{vv:.2f}",
                        ha="center", va="bottom", fontsize=5.9, fontweight="bold", color=C_VERUS)
                ax.text(xi + w / 2 + gap / 2, rv + 0.018, f"{rv:.2f}",
                        ha="center", va="bottom", fontsize=5.9, fontweight="bold", color=C_ROCQ)

            ax.set_xticks(x)
            ax.set_xticklabels([lbl for _, lbl in metrics], fontsize=7.0)
            ax.set_xlim(-0.55, 2.55)
            ax.set_ylim(0.40, 1.02)
            ax.set_yticks([0.50, 0.75, 1.00])
            ax.set_yticklabels(["0.50", "0.75", "1.00"], fontsize=6.8)
            ax.set_title(title, loc="left", fontsize=7.5, fontweight="bold", pad=5)
            if idx == 0:
                ax.set_ylabel("Winner agreement", fontsize=7.2, labelpad=2.5)
            else:
                ax.tick_params(axis="y", length=0)

        p_v = mpatches.Patch(facecolor=C_VERUS, edgecolor="none", label="Verus")
        p_r = mpatches.Patch(facecolor=C_ROCQ, edgecolor="none", label="Rocq")
        h_ch = plt.Line2D([], [], color=C_REF, linestyle="--", linewidth=0.85, label="Chance (0.50)")
        fig.legend(handles=[p_v, p_r, h_ch], loc="upper center", bbox_to_anchor=(0.52, 1.16),
                   ncol=3, frameon=False, fontsize=6.8, handlelength=1.1, handleheight=0.75,
                   columnspacing=1.1)

        save(fig, out_dir, "fig_repeated_repair_stability", also_png=also_png)


def plot_fig6(out_dir: Path, *, also_png: bool = False) -> None:
    models = [
        ("random_expected", "Random"),
        ("choose_fewer_proof_tokens", "Greedy"),
        ("prob_logistic_l2", "Logistic"),
        ("prob_random_forest", "RF clf."),
        ("prob_extra_trees", "ExtraTrees clf."),
        ("prob_hist_gradient_boosting", "HGB clf."),
        ("reg_ridge", "Ridge reg."),
        ("reg_random_forest", "RF reg."),
        ("reg_extra_trees", "ExtraTrees reg."),
        ("reg_hist_gradient_boosting", "HGB reg."),
    ]
    endpoints = ("proof_local_edits", "agent_tokens", "elapsed_seconds")
    ep_labels = ("PLE", "Tokens", "Seconds")

    with (FROZEN / "model-comparison/endpoint_accuracy_auc_matrix.csv").open(newline="") as fh:
        rows = list(csv.DictReader(fh))
    cells = {(r["arm"], r["model"], r["endpoint"]): float(r["auc"]) for r in rows}

    low, high = 0.46, 0.74
    stops = [
        (0.46, "#F1CFC4"),
        (0.50, "#F6F8FA"),
        (0.58, "#C6DDF0"),
        (0.66, "#548EC0"),
        (0.74, "#1C4F7E"),
    ]
    cmap = LinearSegmentedColormap.from_list(
        "proofgauge_auc", [((v - low) / (high - low), c) for v, c in stops], N=512
    )
    norm = Normalize(low, high)

    with plt.rc_context({**BASE_RC, "font.size": 7.8}):
        fig = plt.figure(figsize=(7.55, 1.96))
        grid = fig.add_gridspec(1, 3, width_ratios=(3.0, 3.0, 0.085),
                                left=0.165, right=0.905, top=0.88, bottom=0.12, wspace=0.11)
        im = None
        for idx, (arm, title) in enumerate((("verus", "(a)  Verus"), ("rocq", "(b)  Rocq"))):
            ax = fig.add_subplot(grid[idx])
            vals = np.array([[cells[arm, m, ep] for ep in endpoints] for m, _ in models])
            col_max = np.round(vals, 2).max(axis=0)

            im = ax.imshow(vals, norm=norm, cmap=cmap, aspect="auto")
            ax.set_title(title, loc="left", fontsize=8.5, fontweight="bold", pad=5)
            ax.set_xticks(range(3), labels=ep_labels, fontsize=7.6)
            ax.set_yticks(range(len(models)),
                          labels=[lbl if idx == 0 else "" for _, lbl in models],
                          fontsize=7.4)

            ax.set_xticks([0.5, 1.5], minor=True)
            ax.set_yticks([i + 0.5 for i in range(len(models) - 1)], minor=True)
            ax.grid(which="minor", color="white", linewidth=0.9)
            ax.axhline(1.5, color="white", linewidth=2.6, zorder=4)
            ax.axhline(5.5, color="white", linewidth=2.6, zorder=4)
            ax.tick_params(which="both", length=0, pad=3.5)
            for sp in ax.spines.values():
                sp.set_visible(False)

            for y_i in range(len(models)):
                for x_i in range(3):
                    v = vals[y_i, x_i]
                    is_best = (y_i >= 2) and (round(v, 2) == col_max[x_i])
                    txt_col = "white" if v >= 0.655 else C_INK
                    ax.text(x_i, y_i, f"{v:.2f}", ha="center", va="center",
                            fontsize=7.4, fontweight="bold" if is_best else "normal",
                            color=txt_col, zorder=5)

            if idx == 0:
                for g_lbl, r_top, r_bot in [("Base", 0, 1), ("Clf.", 2, 5), ("Reg.", 6, 9)]:
                    y_top = 1.0 - (r_top + 0.12) / 10.0
                    y_bot = 1.0 - (r_bot + 0.88) / 10.0
                    y_c = 0.5 * (y_top + y_bot)
                    ax.plot([-0.43, -0.43], [y_bot, y_top], color="#94A3B8", lw=0.9,
                            transform=ax.transAxes, clip_on=False)
                    ax.text(-0.45, y_c, g_lbl, ha="right", va="center", rotation=90,
                            fontsize=6.5, fontweight="bold", color=C_MUTED,
                            transform=ax.transAxes, clip_on=False)

        cax = fig.add_subplot(grid[2])
        bar = fig.colorbar(im, cax=cax, ticks=(0.46, 0.50, 0.60, 0.70, 0.74))
        bar.set_ticklabels(("0.46", "0.50", "0.60", "0.70", "0.74"))
        bar.ax.set_title("AUC", fontsize=7.6, fontweight="bold", pad=5, color=C_INK)
        bar.ax.axhline(0.50, color=C_MUTED, linewidth=0.8)
        bar.ax.tick_params(labelsize=6.8, length=2, pad=2.5, colors=C_MUTED)
        bar.outline.set_visible(False)

        save(fig, out_dir, "fig_model_auc_matrix", also_png=also_png)


def plot_fig7(out_dir: Path, *, also_png: bool = True) -> None:
    fv = {}
    with (FROZEN / "feature-diagnostics/feature_view_unified_line_edit_learned_only_summary.csv").open() as fh:
        for r in csv.DictReader(fh):
            fv[(r["Internal"], r["Arm"])] = (float(r["AUC"]), float(r["Reg."]))

    views = [
        ("size_and_layout", "Size & layout"),
        ("structure_only_v2", "Proof scaffold"),
        ("event_interaction_only_v2", "Event linkage"),
        ("full_atomic_v2", "Proof + linkage"),
        ("full_atomic_v2_plus_event_controls", "+ event family"),
    ]

    ev_auc = {}
    with (FROZEN / "feature-diagnostics/event_family_auc.csv").open() as fh:
        for r in csv.DictReader(fh):
            ev_auc[(r["family"].strip(), r["arm"].strip().lower())] = float(r["auc"])

    events = [
        ("boundary-case-support", "Boundary"),
        ("contract-evolution", "Contract"),
        ("exec-behavior-evolution", "Behavior"),
        ("representation-refactoring", "Repr."),
    ]

    with plt.rc_context({**BASE_RC, "font.size": 7.4}):
        fig = plt.figure(figsize=(7.55, 1.82))
        gs = fig.add_gridspec(1, 3, width_ratios=[1.12, 1.08, 1.25], wspace=0.28)
        ax0 = fig.add_subplot(gs[0])
        ax1 = fig.add_subplot(gs[1], sharey=ax0)
        ax2 = fig.add_subplot(gs[2])

        y = np.arange(len(views))[::-1]
        v_labels = [lbl for _, lbl in views]

        style_ax(ax0, hide_y_ticks=True, grid_axis="")
        for gx in (0.6, 0.7):
            ax0.axvline(gx, color=C_GRID, linewidth=0.58, zorder=0)
        for yi in y:
            ax0.axhline(yi, color=C_GRID, linewidth=0.75, zorder=0)
        ax0.axvline(0.50, color=C_REF, linestyle="--", linewidth=0.85, zorder=1)

        for yi, (vk, _) in zip(y, views):
            va, _ = fv[(vk, "Verus")]
            ra, _ = fv[(vk, "Rocq")]
            if abs(va - ra) < 0.015:
                ax0.scatter([va], [yi + 0.08], s=36, color=C_VERUS, edgecolors="white",
                            linewidths=0.8, marker="o", zorder=5)
                ax0.scatter([ra], [yi - 0.08], s=32, color=C_ROCQ, edgecolors="white",
                            linewidths=0.8, marker="s", zorder=5)
            else:
                ax0.plot([va, ra], [yi, yi], color=C_CONN, linewidth=1.7, zorder=2)
                ax0.scatter([va], [yi], s=36, color=C_VERUS, edgecolors="white",
                            linewidths=0.8, marker="o", zorder=5)
                ax0.scatter([ra], [yi], s=32, color=C_ROCQ, edgecolors="white",
                            linewidths=0.8, marker="s", zorder=5)

        ax0.set_yticks(y)
        ax0.set_yticklabels(v_labels, fontsize=7.2)
        ax0.set_xlim(0.45, 0.78)
        ax0.set_ylim(-0.55, 4.55)
        ax0.set_xticks([0.5, 0.6, 0.7])
        ax0.set_xlabel("AUC", fontsize=7.5, labelpad=2.5)
        ax0.set_title("(a)  Feature-view AUC", loc="left", fontsize=8.1, fontweight="bold", pad=6)

        style_ax(ax1, hide_y_ticks=True, grid_axis="")
        for gx in (0.2, 0.4):
            ax1.axvline(gx, color=C_GRID, linewidth=0.58, zorder=0)
        for yi in y:
            ax1.axhline(yi, color=C_GRID, linewidth=0.75, zorder=0)
        ax1.axvline(0.0, color=C_REF, linestyle="--", linewidth=0.85, zorder=1)

        for yi, (vk, _) in zip(y, views):
            _, vr = fv[(vk, "Verus")]
            _, rr = fv[(vk, "Rocq")]
            ax1.plot([vr, rr], [yi, yi], color=C_CONN, linewidth=1.7, zorder=2)
            ax1.scatter([vr], [yi], s=36, color=C_VERUS, edgecolors="white",
                        linewidths=0.8, marker="o", zorder=5)
            ax1.scatter([rr], [yi], s=32, color=C_ROCQ, edgecolors="white",
                        linewidths=0.8, marker="s", zorder=5)

        plt.setp(ax1.get_yticklabels(), visible=False)
        ax1.set_xlim(-0.02, 0.54)
        ax1.set_xticks([0.0, 0.2, 0.4])
        ax1.set_xlabel("Regret recovery", fontsize=7.5, labelpad=2.5)
        ax1.set_title("(b)  Regret recovery", loc="left", fontsize=8.1, fontweight="bold", pad=6)

        pos2 = ax2.get_position()
        ax2.set_position([pos2.x0 + 0.045, pos2.y0, pos2.width - 0.03, pos2.height])

        style_ax(ax2, hide_y_ticks=True, grid_axis="")
        for gx in (0.6, 0.7, 0.8):
            ax2.axvline(gx, color=C_GRID, linewidth=0.58, zorder=0)
        ye = np.arange(len(events))[::-1]
        for yi in ye:
            ax2.axhline(yi, color=C_GRID, linewidth=0.75, zorder=0)
        ax2.axvline(0.50, color=C_REF, linestyle="--", linewidth=0.85, zorder=1)

        for yi, (ek, _) in zip(ye, events):
            va = ev_auc[(ek, "verus")]
            ra = ev_auc[(ek, "rocq")]
            ax2.plot([va, ra], [yi, yi], color=C_CONN, linewidth=1.7, zorder=2)
            ax2.scatter([va], [yi], s=36, color=C_VERUS, edgecolors="white",
                        linewidths=0.8, marker="o", zorder=5)
            ax2.scatter([ra], [yi], s=32, color=C_ROCQ, edgecolors="white",
                        linewidths=0.8, marker="s", zorder=5)
            if va <= ra:
                ax2.text(va - 0.015, yi, f"{va:.3f}", ha="right", va="center",
                         fontsize=6.5, fontweight="bold", color=C_VERUS)
                ax2.text(ra + 0.015, yi, f"{ra:.3f}", ha="left", va="center",
                         fontsize=6.5, fontweight="bold", color=C_ROCQ)
            else:
                ax2.text(ra - 0.015, yi, f"{ra:.3f}", ha="right", va="center",
                         fontsize=6.5, fontweight="bold", color=C_ROCQ)
                ax2.text(va + 0.015, yi, f"{va:.3f}", ha="left", va="center",
                         fontsize=6.5, fontweight="bold", color=C_VERUS)

        ax2.set_yticks(ye)
        ax2.set_yticklabels([lbl for _, lbl in events], fontsize=7.2)
        ax2.set_ylim(-0.55, 3.55)
        ax2.set_xlim(0.47, 0.855)
        ax2.set_xticks([0.5, 0.6, 0.7, 0.8])
        ax2.set_xlabel("AUC", fontsize=7.5, labelpad=2.5)
        ax2.set_title("(c)  Event-family AUC", loc="left", fontsize=8.1, fontweight="bold", pad=6)

        h_v = plt.Line2D([], [], marker="o", linestyle="none", markersize=5.4,
                         markerfacecolor=C_VERUS, markeredgecolor="white", markeredgewidth=0.6,
                         label="Verus")
        h_r = plt.Line2D([], [], marker="s", linestyle="none", markersize=5.0,
                         markerfacecolor=C_ROCQ, markeredgecolor="white", markeredgewidth=0.6,
                         label="Rocq")
        fig.legend(handles=[h_v, h_r], loc="upper center", bbox_to_anchor=(0.50, 1.105),
                   ncol=2, frameon=False, fontsize=7.6, handletextpad=0.35, columnspacing=1.6)

        save(fig, out_dir, "fig_prediction_diagnostics", also_png=also_png)


def plot_fig8(out_dir: Path, *, also_png: bool = False) -> None:
    sens = json.loads((FROZEN / "agent-sensitivity/agent_sensitivity_summary.json").read_text())["runners"]
    primary_ref = {}
    with (FROZEN / "feature-diagnostics/feature_view_unified_line_edit_learned_only_summary.csv").open() as fh:
        for r in csv.DictReader(fh):
            if r["Arm"] == "Verus" and r["Internal"] == "full_atomic_v2":
                primary_ref["verus"] = {"selector_accuracy": float(r["Acc"]), "regret_recovery": float(r["Reg."])}
            elif r["Arm"] == "Rocq" and r["Internal"] == "size_and_layout":
                primary_ref["rocq"] = {"selector_accuracy": float(r["Acc"]), "regret_recovery": float(r["Reg."])}

    metrics = [
        ("direction_agreement", "Dir. agree."),
        ("selector_accuracy", "Accuracy"),
        ("regret_recovery", "Recovery"),
    ]

    with plt.rc_context({**BASE_RC, "font.size": 7.0}):
        fig, axes = plt.subplots(1, 2, figsize=(3.95, 1.22), sharey=True,
                                 gridspec_kw={"wspace": 0.16})
        y = np.arange(len(metrics))[::-1]
        off = 0.17

        for idx, (arm, title, col) in enumerate((
            ("verus", "(a) Verus", C_VERUS),
            ("rocq", "(b) Rocq", C_ROCQ),
        )):
            ax = axes[idx]
            style_ax(ax, hide_y_ticks=True, grid_axis="x")
            for yi in y:
                ax.axhline(yi, color=C_GRID, linewidth=0.75, zorder=0)

            for yi, (mk, _) in zip(y, metrics):
                v_gem = float(sens["agy-gemini-4-hydrogen-high"][arm][mk])
                v_sol = float(sens["codex-gpt-6.2-sol-high"][arm][mk])

                pref = primary_ref[arm].get(mk)
                if pref is not None:
                    ax.plot([pref, pref], [yi - 0.32, yi + 0.32], color=C_INK,
                            linestyle=(0, (2.2, 1.4)), linewidth=1.05, alpha=0.75, zorder=2)

                def _place_lbl(val: float, y_pos: float, bold: bool) -> None:
                    put_left = (pref is not None) and (val < pref) and ((pref - val) < 0.22)
                    if put_left:
                        ax.text(val - 0.036, y_pos, f"{val:.2f}", va="center", ha="right",
                                fontsize=6.2, fontweight="bold" if bold else "normal", color=col)
                    else:
                        ax.text(val + 0.036, y_pos, f"{val:.2f}", va="center", ha="left",
                                fontsize=6.2, fontweight="bold" if bold else "normal", color=col)

                ax.scatter([v_gem], [yi + off], s=26, facecolors="white",
                           edgecolors=col, linewidths=1.45, marker="o", zorder=5)
                _place_lbl(v_gem, yi + off, bold=False)

                ax.scatter([v_sol], [yi - off], s=28, facecolors=col,
                           edgecolors="white", linewidths=0.65, marker="o", zorder=5)
                _place_lbl(v_sol, yi - off, bold=True)

            ax.set_yticks(y)
            if idx == 0:
                ax.set_yticklabels([lbl for _, lbl in metrics], fontsize=6.9)
            ax.set_ylim(-0.52, 2.52)
            ax.set_xlim(0.10, 0.96)
            ax.set_xticks([0.25, 0.50, 0.75])
            ax.set_xticklabels(["0.25", "0.50", "0.75"], fontsize=6.6)
            ax.set_xlabel("Score", fontsize=7.0, labelpad=2.0)
            ax.set_title(title, loc="left", fontsize=7.6, fontweight="bold", pad=5)

        h_gem = plt.Line2D([], [], marker="o", linestyle="none", markersize=4.6,
                           markerfacecolor="white", markeredgecolor=C_MUTED, markeredgewidth=1.3,
                           label="Gemini 4")
        h_sol = plt.Line2D([], [], marker="o", linestyle="none", markersize=4.8,
                           markerfacecolor=C_MUTED, markeredgecolor="white", markeredgewidth=0.5,
                           label="GPT-6.2-Sol")
        h_pri = plt.Line2D([], [], color=C_INK, linestyle=(0, (2.2, 1.4)), linewidth=1.05,
                           label="Primary (Terra)")
        fig.legend(handles=[h_gem, h_sol, h_pri], loc="upper center", bbox_to_anchor=(0.54, 1.165),
                   ncol=3, frameon=False, fontsize=6.5, handletextpad=0.3,
                   handlelength=1.2, columnspacing=0.95)

        save(fig, out_dir, "fig_repair_agent_sensitivity", also_png=also_png)


def main() -> None:
    parser = argparse.ArgumentParser(description="Render unified publication figures (Figs. 3-8) from frozen results.")
    parser.add_argument("--output-dir", type=Path, default=REPO / "output/paper-figures")
    parser.add_argument("--png", action="store_true", help="Also emit 300-DPI PNG previews alongside PDFs.")
    args = parser.parse_args()

    plot_fig3(args.output_dir, also_png=args.png)
    plot_fig4(args.output_dir, also_png=args.png)
    plot_fig5(args.output_dir, also_png=args.png)
    plot_fig6(args.output_dir, also_png=args.png)
    plot_fig7(args.output_dir, also_png=args.png)
    plot_fig8(args.output_dir, also_png=args.png)
    print(f"Rendered Figs. 3-8 into {args.output_dir}")


if __name__ == "__main__":
    main()
