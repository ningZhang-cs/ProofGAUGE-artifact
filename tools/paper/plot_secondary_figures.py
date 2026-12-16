#!/usr/bin/env python3
"""Plot publication-grade Fig. 5 (Repeated-Repair Stability) and Fig. 8 (Repair-Agent Sensitivity)
directly from frozen ProofGAUGE secondary summaries."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

REPO = Path(__file__).resolve().parents[2]
FROZEN = REPO / "data/frozen/paper-results"

mpl.rcParams["pdf.fonttype"] = 42
mpl.rcParams["ps.fonttype"] = 42
mpl.rcParams["font.family"] = "sans-serif"
mpl.rcParams["font.sans-serif"] = ["DejaVu Sans", "Helvetica", "Arial"]


def plot_fig5_repeated_repair(out_pdf: Path) -> None:
    data = json.loads((FROZEN / "repeated-repair/repeated_repair_summary.json").read_text(encoding="utf-8"))
    verus = data["arms"]["verus"]["metrics"]
    rocq = data["arms"]["rocq"]["metrics"]

    keys = ["ple", "seconds", "tokens"]
    labels = ["PLE", "Time", "Tokens"]
    x = np.arange(len(keys))
    w = 0.37

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(4.45, 1.85), dpi=300)
    fig.subplots_adjust(left=0.125, right=0.985, bottom=0.16, top=0.67, wspace=0.44)

    c_verus = "#3A6EA5"
    c_rocq = "#D4D7DC"

    # Panel a: Agreement with original run (base vs. reruns)
    v_stab = [verus[k]["winner_agreement"] for k in keys]
    r_stab = [rocq[k]["winner_agreement"] for k in keys]
    b1 = ax1.bar(x - w / 2, v_stab, width=w, color=c_verus, edgecolor="#1F2937", linewidth=0.8, label="Verus", zorder=3)
    b2 = ax1.bar(x + w / 2, r_stab, width=w, color=c_rocq, edgecolor="#1F2937", linewidth=0.8, label="Rocq", zorder=3)
    ax1.axhline(0.5, color="#9CA3AF", linestyle="--", linewidth=0.85, zorder=2)
    ax1.set_ylim(0.0, 1.09)
    ax1.set_yticks([0.0, 0.5, 1.0])
    ax1.set_yticklabels(["0.0", "0.5", "1.0"], fontsize=9.0)
    ax1.set_ylabel("agreement", fontsize=9.2, labelpad=3)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=9.0)
    ax1.yaxis.grid(True, color="#E5E7EB", linewidth=0.8, zorder=0)
    ax1.set_axisbelow(True)
    for bar, val, dx in [(b, v, -0.025) for b, v in zip(b1, v_stab)] + [(b, v, 0.025) for b, v in zip(b2, r_stab)]:
        ax1.text(
            bar.get_x() + bar.get_width() / 2 + dx,
            val + 0.032,
            f"{val:.2f}",
            ha="center",
            va="bottom",
            fontsize=6.8,
            fontweight="bold",
            color="#111827",
        )
    ax1.text(-0.22, 1.11, "a", transform=ax1.transAxes, fontsize=10.2, fontweight="bold", va="bottom", ha="left")
    ax1.text(0.00, 1.11, "Original vs. reruns", transform=ax1.transAxes, fontsize=9.5, va="bottom", ha="left")

    # Panel b: Rerun-to-rerun pairwise winner agreement (unbiased by base selection)
    v_rr = [verus[k]["rerun_vs_rerun_agreement"] for k in keys]
    r_rr = [rocq[k]["rerun_vs_rerun_agreement"] for k in keys]
    b3 = ax2.bar(x - w / 2, v_rr, width=w, color=c_verus, edgecolor="#1F2937", linewidth=0.8, zorder=3)
    b4 = ax2.bar(x + w / 2, r_rr, width=w, color=c_rocq, edgecolor="#1F2937", linewidth=0.8, zorder=3)
    ax2.axhline(0.5, color="#9CA3AF", linestyle="--", linewidth=0.85, zorder=2)
    ax2.set_ylim(0.0, 1.09)
    ax2.set_yticks([0.0, 0.5, 1.0])
    ax2.set_yticklabels(["0.0", "0.5", "1.0"], fontsize=9.0)
    ax2.set_ylabel("agreement", fontsize=9.2, labelpad=3)
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=9.0)
    ax2.yaxis.grid(True, color="#E5E7EB", linewidth=0.8, zorder=0)
    ax2.set_axisbelow(True)
    for bar, val, dx in [(b, v, -0.025) for b, v in zip(b3, v_rr)] + [(b, v, 0.025) for b, v in zip(b4, r_rr)]:
        ax2.text(
            bar.get_x() + bar.get_width() / 2 + dx,
            val + 0.032,
            f"{val:.2f}",
            ha="center",
            va="bottom",
            fontsize=6.8,
            fontweight="bold",
            color="#111827",
        )
    ax2.text(-0.22, 1.11, "b", transform=ax2.transAxes, fontsize=10.2, fontweight="bold", va="bottom", ha="left")
    ax2.text(0.00, 1.11, "Rerun vs. rerun", transform=ax2.transAxes, fontsize=9.5, va="bottom", ha="left")

    for ax in (ax1, ax2):
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.spines["left"].set_linewidth(0.95)
        ax.spines["bottom"].set_linewidth(0.95)
        ax.tick_params(axis="x", length=0, pad=3.5)
        ax.tick_params(axis="y", length=3.5, width=0.95, pad=2.5)

    handles, leg_labels = ax1.get_legend_handles_labels()
    fig.legend(
        handles,
        leg_labels,
        loc="upper center",
        bbox_to_anchor=(0.54, 1.02),
        ncol=2,
        frameon=False,
        fontsize=9.4,
        handlelength=1.15,
        handleheight=0.88,
        columnspacing=1.3,
    )

    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, bbox_inches="tight", pad_inches=0.03)
    plt.close(fig)


def plot_fig8_agent_sensitivity(out_pdf: Path) -> None:
    data = json.loads((FROZEN / "agent-sensitivity/agent_sensitivity_summary.json").read_text(encoding="utf-8"))
    runners = [
        ("agy-gemini-4-hydrogen-high", "Antigravity\n(Gemini 4)"),
        ("codex-gpt-6.2-sol-high", "Codex CLI\n(GPT-6.2-Sol)"),
    ]
    col_labels = ["Direction\nagreement", "Accuracy", "Recovery"]

    fig = plt.figure(figsize=(5.35, 1.68), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.0, 0.052], wspace=0.14)
    ax_v = fig.add_subplot(gs[0, 0])
    ax_r = fig.add_subplot(gs[0, 1])
    cax = fig.add_subplot(gs[0, 2])
    fig.subplots_adjust(left=0.195, right=0.93, top=0.82, bottom=0.23)

    cmap = plt.cm.Blues
    im = None
    for ax, arm, title in ((ax_v, "verus", "Verus"), (ax_r, "rocq", "Rocq")):
        mat = np.zeros((len(runners), 3), dtype=float)
        for i, (rkey, _) in enumerate(runners):
            row = data["runners"][rkey][arm]
            mat[i, 0] = row["direction_agreement"]
            mat[i, 1] = row["selector_accuracy"]
            mat[i, 2] = row["regret_recovery"]

        im = ax.imshow(mat, cmap=cmap, vmin=0.0, vmax=1.0, aspect="auto")
        ax.set_title(title, fontsize=10.5, fontweight="bold", pad=6)
        ax.set_xticks(np.arange(3))
        ax.set_xticklabels(col_labels, fontsize=7.6)
        ax.set_yticks(np.arange(len(runners)))
        if arm == "verus":
            ax.set_yticklabels([lbl for _, lbl in runners], fontsize=8.2)
        else:
            ax.set_yticklabels([])

        # Clean white borders between cells
        ax.set_xticks(np.arange(-0.5, 3, 1), minor=True)
        ax.set_yticks(np.arange(-0.5, len(runners), 1), minor=True)
        ax.grid(which="minor", color="white", linestyle="-", linewidth=2.0)
        ax.tick_params(which="both", length=0, pad=4)
        for spine in ax.spines.values():
            spine.set_visible(False)

        for i in range(mat.shape[0]):
            for j in range(mat.shape[1]):
                val = mat[i, j]
                txt_color = "white" if val >= 0.55 else "#111827"
                ax.text(
                    j,
                    i,
                    f"{val:.2f}",
                    ha="center",
                    va="center",
                    fontsize=9.2,
                    fontweight="bold",
                    color=txt_color,
                )

    cb = fig.colorbar(im, cax=cax, ticks=[0.0, 0.5, 1.0])
    cb.ax.set_yticklabels(["0.0", "0.5", "1.0"], fontsize=8.0)
    cb.outline.set_visible(False)
    cb.ax.tick_params(length=2.5, width=0.8, pad=2)

    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, bbox_inches="tight", pad_inches=0.03)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--figures-dir", type=Path, required=True)
    args = parser.parse_args()
    plot_fig5_repeated_repair(args.figures_dir / "fig_repeated_repair_stability.pdf")
    plot_fig8_agent_sensitivity(args.figures_dir / "fig_repair_agent_sensitivity.pdf")
    print("Wrote fig_repeated_repair_stability.pdf and fig_repair_agent_sensitivity.pdf")


if __name__ == "__main__":
    main()
