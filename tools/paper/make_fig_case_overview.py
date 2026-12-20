#!/usr/bin/env python3
"""Draw Figure 1 (running CommitMask::set case) and Figure 2 (ProofGAUGE overview)
in the unified palette and typography of Figures 3-8.

Proof A is steel blue and proof B is terracotta throughout; the evolution event E
is muted forest green. In Figure 1, the patch-line squares encode edit region in
neutral tones (light gray = shared spec change, dark slate = proof-body repair)
so the colors keep meaning A and B only.

Usage:
    python3 tools/paper/make_fig_case_overview.py [OUTPUT_DIR] [--svg]
"""
from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Rectangle

# Unified visual tokens aligned with tools/paper/plot_paper_figures.py
INK = "#1E293B"
MUTED = "#475569"
RULE = "#CBD5E1"
A_COL = "#235A8C"
A_LIGHT = "#E1ECF6"
B_COL = "#C05237"
B_LIGHT = "#F8E3DC"
E_COL = "#2E6F56"
E_LIGHT = "#E0EFE9"
SPEC = "#AAB6C2"
BODY = "#475569"
BOX = "#F4F6F8"
WIDTH = 7.16  # inches: IEEE text width
MONO = "DejaVu Sans Mono"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Arial", "Helvetica", "DejaVu Sans"],
    "font.size": 7.6,
    "text.color": INK,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "svg.fonttype": "path",
})


def canvas(height: float):
    fig = plt.figure(figsize=(WIDTH, height))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, height)
    ax.axis("off")
    return fig, ax


def box(ax, x, y, w, h, face=BOX, edge=RULE, lw=0.7, pad=0.0, rounding=0.04):
    ax.add_patch(FancyBboxPatch(
        (x, y), w, h,
        boxstyle=f"round,pad={pad},rounding_size={rounding}",
        facecolor=face, edgecolor=edge, linewidth=lw,
    ))


def badge(ax, x, y, letter, colour, light, size=0.19):
    """Square letter badge with its lower-left corner at (x, y)."""
    ax.add_patch(Rectangle(
        (x, y), size, size,
        facecolor=light, edgecolor=colour, linewidth=0.95,
    ))
    ax.text(
        x + size / 2, y + size / 2 - 0.004, letter,
        ha="center", va="center", fontsize=8.0, fontweight="bold", color=colour,
    )


def arrow(ax, start, end, colour=MUTED, lw=0.8, rad=0.0):
    ax.add_patch(FancyArrowPatch(
        start, end, arrowstyle="-|>", mutation_scale=7,
        color=colour, linewidth=lw, shrinkA=0, shrinkB=0,
        connectionstyle=f"arc3,rad={rad}",
    ))


def heading(ax, x, y, text, number=None):
    if number is not None:
        ax.add_patch(plt.Circle((x + 0.078, y), 0.078, color=INK))
        ax.text(
            x + 0.078, y - 0.003, str(number),
            ha="center", va="center", fontsize=7.2, fontweight="bold", color="white",
        )
        x += 0.215
    ax.text(x, y, text, ha="left", va="center", fontsize=8.6, fontweight="bold")


# ---------------------------------------------------------------- Figure 1
def figure_case(out: Path, *, also_svg: bool = False) -> None:
    """Running example: MA__commit_mask__impl__set__event_04 (pair-cc216b5ab0825b0b).

    Exact counts from data/frozen/proofgauge-v1/case-studies/figure1-commit-mask/:
      - Shared spec change (CommitMask::view): 7 raw lines (4 removed, 3 added)
      - Variant A: pre_repair_success=True, 0 raw proof lines (0 PLE) -> 7 total
      - Variant B: pre_repair_success=False, 21 raw proof lines (17 removed, 4 added;
                   20 nontrivial PLE lines) -> 28 total
    """
    H = 1.96
    fig, ax = canvas(H)
    top, mid, bottom = 1.70, 0.94, 0.06
    c1, c2, c3 = 0.0, 2.38, 5.26

    ax.text(c1, 1.855, "Verus  ", ha="left", va="center", fontsize=8.6, fontweight="bold")
    ax.text(
        c1 + 0.41, 1.855, "CommitMask::set",
        ha="left", va="center", fontsize=8.2, fontweight="bold", family=MONO,
    )
    ax.text(
        c2 + 0.03, 1.855, "Two accepted proofs, two repairs",
        ha="left", va="center", fontsize=8.6, fontweight="bold",
    )
    ax.text(
        c3 + 0.03, 1.855, "Raw patch lines",
        ha="left", va="center", fontsize=8.6, fontweight="bold",
    )
    ax.plot([0, WIDTH], [top + 0.04, top + 0.04], color=INK, lw=0.75)
    ax.plot([c2, WIDTH], [mid, mid], color=RULE, lw=0.6)
    for x in (c2 - 0.10, c3 - 0.10):
        ax.plot([x, x], [bottom, top - 0.04], color=RULE, lw=0.6)

    # Left column: task context + representation refactoring event.
    box(ax, c1, bottom, c2 - 0.22, top - bottom - 0.06, face=BOX, edge="none")
    ax.text(c1 + 0.08, 1.50, "Context", fontsize=7.2, fontweight="bold", color=MUTED)
    ax.text(c1 + 0.08, 1.34, "The view is the set of indices of", fontsize=7.4)
    ax.text(c1 + 0.08, 1.20, "the set bits in eight 64-bit words.", fontsize=7.4)
    cell = 0.242
    for k in range(8):
        x = c1 + 0.08 + k * cell
        ax.add_patch(Rectangle(
            (x, 0.92), cell, 0.17,
            facecolor="white", edgecolor=MUTED, linewidth=0.6,
        ))
        ax.text(
            x + cell / 2, 1.005, str(k),
            ha="center", va="center", fontsize=7.1, color=MUTED,
        )
    ax.text(c1 + 0.08, 0.83, "index 0", fontsize=6.5, color=MUTED, va="center")
    ax.text(c1 + 0.08 + 8 * cell, 0.83, "index 511", fontsize=6.5, color=MUTED, va="center", ha="right")

    ax.text(c1 + 0.08, 0.64, "Refactored spec  view()", fontsize=7.2, fontweight="bold", color=E_COL)
    ax.text(c1 + 0.08, 0.49, "flat bit index, replacing (word, bit):", fontsize=7.2)
    ax.text(c1 + 0.08, 0.34, "Set::new(|i: int| 0 <= i < 512", fontsize=6.4, family=MONO)
    ax.text(c1 + 0.13, 0.21, "&& is_bit_set(self.mask[i/64],", fontsize=6.4, family=MONO)
    ax.text(c1 + 0.24, 0.10, "(i % 64) as usize))", fontsize=6.4, family=MONO)

    # Middle column: one row per proof variant.
    badge(ax, c2 + 0.03, 1.40, "A", A_COL, A_LIGHT)
    ax.text(
        c2 + 0.30, 1.495, "Spec edit only",
        fontsize=8.2, fontweight="bold", color=A_COL, va="center",
    )
    ax.text(
        c2 + 0.30, 1.27, "Target equality does not unpack old view();",
        fontsize=7.2, va="center",
    )
    ax.text(
        c2 + 0.30, 1.13, "Verus verifies the refactored spec directly.",
        fontsize=7.2, va="center",
    )

    badge(ax, c2 + 0.03, 0.65, "B", B_COL, B_LIGHT)
    ax.text(
        c2 + 0.30, 0.745, "Rewrite tuple-set witnesses",
        fontsize=8.2, fontweight="bold", color=B_COL, va="center",
    )
    steps = [
        ("Drop tuple sets", "s, a, b over (word, bit)"),
        ("Drop witnesses", "choose|t| x == t.0*64 + t.1"),
        ("Flat-index proof", "x / 64 bounds & bitwise OR"),
    ]
    for k, (what, how) in enumerate(steps):
        y = 0.51 - k * 0.165
        ax.text(c2 + 0.30, y, str(k + 1), fontsize=7.4, fontweight="bold", color=B_COL, va="center")
        ax.text(c2 + 0.43, y, what, fontsize=7.3, va="center")
        ax.text(c2 + 1.42, y, how, fontsize=6.9, color=MUTED, va="center")

    # Right column: squares encode edit region; total takes the proof's color.
    sq, gap = 0.105, 0.020

    def squares(y_top: float, counts: list[tuple[str, int]]) -> None:
        n = 0
        for colour, count in counts:
            for _ in range(count):
                row, col = divmod(n, 10)
                ax.add_patch(Rectangle(
                    (c3 + 0.03 + col * (sq + gap), y_top - row * (sq + gap)),
                    sq, sq, facecolor=colour, edgecolor="none",
                ))
                n += 1

    # Legend for squares.
    for k, (colour, label) in enumerate([(SPEC, "spec"), (BODY, "proof body")]):
        x = c3 + 0.03 + k * 0.62
        ax.add_patch(Rectangle((x, 1.59), 0.075, 0.075, facecolor=colour, edgecolor="none"))
        ax.text(x + 0.11, 1.627, label, fontsize=6.8, color=MUTED, va="center")

    # Row A: 7 shared spec lines + 0 proof-body lines = 7 total (0 PLE).
    squares(1.36, [(SPEC, 7)])
    ax.text(
        WIDTH - 0.03, 1.415, "7",
        ha="right", va="center", fontsize=13, fontweight="bold", color=A_COL,
    )
    ax.text(c3 + 0.03, 1.20, "7 spec lines (4 removed, 3 added)", fontsize=7.0, color=MUTED, va="center")
    ax.text(c3 + 0.03, 1.07, "+ 0 proof-body lines (0 PLE)", fontsize=7.0, color=MUTED, va="center")

    # Row B: 7 shared spec lines + 21 raw proof-body lines = 28 total (20 PLE).
    squares(0.70, [(SPEC, 7), (BODY, 21)])
    ax.text(
        WIDTH - 0.03, 0.71, "28",
        ha="right", va="center", fontsize=13, fontweight="bold", color=B_COL,
    )
    ax.text(c3 + 0.03, 0.28, "7 spec lines + 21 proof lines", fontsize=7.0, color=MUTED, va="center")
    ax.text(c3 + 0.03, 0.15, "(17 removed, 4 added; 20 PLE)", fontsize=7.0, color=MUTED, va="center")

    fig.savefig(out / "case.pdf")
    if also_svg:
        fig.savefig(out / "case.svg")
    plt.close(fig)


# ---------------------------------------------------------------- Figure 2
def figure_overview(out: Path, *, also_svg: bool = False) -> None:
    """Three-stage ProofGAUGE overview diagram (data-independent)."""
    H = 1.86
    fig, ax = canvas(H)
    p1, p2, p3 = 0.0, 2.26, 4.84
    head = 1.74
    heading(ax, p1, head, "Prepare a comparison", 1)
    heading(ax, p2, head, "Measure repair costs", 2)
    heading(ax, p3, head, "Predict before repair", 3)
    for x in (p2 - 0.12, p3 - 0.12):
        ax.plot([x, x], [0.04, 1.65], color=RULE, lw=0.6)

    # Panel 1
    box(ax, p1 + 0.27, 1.38, 1.56, 0.21, face="white", edge=INK, lw=0.8)
    ax.text(p1 + 1.05, 1.485, "Original theorem task", ha="center", va="center", fontsize=7.8, fontweight="bold")
    arrow(ax, (p1 + 0.80, 1.38), (p1 + 0.52, 1.15))
    arrow(ax, (p1 + 1.30, 1.38), (p1 + 1.58, 1.15))
    ax.text(p1 + 0.52, 1.06, "Proof agent", ha="center", va="center", fontsize=7.8, fontweight="bold")
    ax.text(p1 + 1.58, 1.06, "Event generator", ha="center", va="center", fontsize=7.8, fontweight="bold")
    badge(ax, p1 + 0.26, 0.70, "A", A_COL, A_LIGHT, size=0.23)
    badge(ax, p1 + 0.56, 0.70, "B", B_COL, B_LIGHT, size=0.23)
    for k in (2, 1, 0):
        ax.add_patch(Rectangle(
            (p1 + 1.46 + 0.032 * k, 0.70 + 0.032 * k), 0.23, 0.23,
            facecolor=E_LIGHT, edgecolor=E_COL, linewidth=0.9,
        ))
    ax.text(p1 + 1.575, 0.815, "E", ha="center", va="center", fontsize=8.4, fontweight="bold", color=E_COL)
    ax.text(p1 + 0.525, 0.55, "two verified proofs", ha="center", va="center", fontsize=7.2, color=MUTED)
    ax.text(p1 + 1.60, 0.55, "evolution events", ha="center", va="center", fontsize=7.2, color=MUTED)
    ax.text(p1 + 0.02, 0.27, "The generator sees the task and its", fontsize=7.2, color=MUTED, va="center")
    ax.text(p1 + 0.02, 0.13, "public context, never the proofs.", fontsize=7.2, color=MUTED, va="center")

    # Panel 2
    ax.text(p2, 1.48, "Apply the same event E to both proofs", fontsize=7.6, va="center")
    rows = [(1.14, "A", A_COL, "Cost A"), (0.72, "B", B_COL, "Cost B")]
    for y, name, colour, cost in rows:
        ax.text(p2 + 0.02, y, "E(", fontsize=8.2, fontweight="bold", color=E_COL, va="center")
        ax.text(p2 + 0.135, y, name, fontsize=8.2, fontweight="bold", color=colour, va="center")
        ax.text(p2 + 0.218, y, ")", fontsize=8.2, fontweight="bold", color=E_COL, va="center")
        arrow(ax, (p2 + 0.31, y), (p2 + 0.45, y))
        box(ax, p2 + 0.45, y - 0.125, 1.32, 0.25, face=BOX, edge=MUTED, lw=0.7)
        ax.text(p2 + 1.11, y, "Repair, verify, audit", ha="center", va="center", fontsize=7.3, fontweight="bold")
        arrow(ax, (p2 + 1.77, y), (p2 + 1.90, y))
        ax.text(p2 + 1.92, y, cost, fontsize=8.0, fontweight="bold", color=colour, va="center")
    ax.text(p2, 0.39, "Same agent, verifier, prompt and budget.", fontsize=7.2, color=MUTED, va="center")
    ax.text(p2, 0.25, "The reference proof and the other repair", fontsize=7.2, color=MUTED, va="center")
    ax.text(p2, 0.11, "are hidden.", fontsize=7.2, color=MUTED, va="center")

    # Panel 3
    tw = 1.16
    box(ax, p3, 0.80, tw, 0.78, face=BOX, edge="none")
    ax.text(p3 + 0.07, 1.46, "Other tasks", fontsize=7.8, fontweight="bold", va="center")
    for k, line in enumerate(["features of A, B, E", "+ measured costs", "label: cheaper proof", "or signed cost gap"]):
        ax.text(
            p3 + 0.07, 1.29 - k * 0.13, line,
            fontsize=7.2, va="center", color=INK if k < 2 else MUTED,
        )
    hx = p3 + tw + 0.13
    box(ax, hx, 0.80, WIDTH - hx - 0.01, 0.78, face="white", edge=RULE, lw=0.7)
    ax.text(hx + 0.07, 1.46, "Held-out task", fontsize=7.8, fontweight="bold", va="center")
    ax.text(hx + 0.07, 1.29, "A", fontsize=7.6, fontweight="bold", color=A_COL, va="center")
    ax.text(hx + 0.145, 1.29, ",", fontsize=7.6, va="center")
    ax.text(hx + 0.195, 1.29, "B", fontsize=7.6, fontweight="bold", color=B_COL, va="center")
    ax.text(hx + 0.295, 1.29, "and", fontsize=7.6, va="center")
    ax.text(hx + 0.505, 1.29, "E", fontsize=7.6, fontweight="bold", color=E_COL, va="center")
    for k, line in enumerate(["features only,", "no repair run"]):
        ax.text(hx + 0.07, 1.15 - k * 0.13, line, fontsize=7.2, va="center")

    bx = p3 - 0.20
    ax.plot([bx - 0.05, bx, bx, bx - 0.05], [1.14, 1.14, 0.72, 0.72], color=MUTED, lw=0.8)
    arrow(ax, (bx, 0.93), (p3, 0.93))

    sx, sw = p3 + 0.42, 1.45
    box(ax, sx, 0.40, sw, 0.24, face="white", edge=INK, lw=0.8)
    ax.text(sx + sw / 2, 0.52, "Trained selector", ha="center", va="center", fontsize=7.8, fontweight="bold")
    arrow(ax, (p3 + tw / 2, 0.80), (sx + 0.35, 0.64))
    arrow(ax, (hx + (WIDTH - hx) / 2, 0.80), (sx + sw - 0.35, 0.64))
    arrow(ax, (sx + sw / 2, 0.40), (sx + sw / 2, 0.27))
    ax.text(sx + sw / 2, 0.18, "Predicted lower-cost proof:", ha="center", va="center", fontsize=7.6, fontweight="bold")
    ax.text(sx + sw / 2 - 0.20, 0.055, "A", ha="center", va="center", fontsize=8.0, fontweight="bold", color=A_COL)
    ax.text(sx + sw / 2, 0.055, "or", ha="center", va="center", fontsize=7.6)
    ax.text(sx + sw / 2 + 0.20, 0.055, "B", ha="center", va="center", fontsize=8.0, fontweight="bold", color=B_COL)

    fig.savefig(out / "fig_method_overview.pdf")
    if also_svg:
        fig.savefig(out / "fig_method_overview.svg")
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description="Render Figures 1 and 2 (CommitMask::set and ProofGAUGE overview).")
    parser.add_argument("output_dir", nargs="?", type=Path, default=Path("output/paper-figures"))
    parser.add_argument("--svg", action="store_true", help="Also emit path-outlined SVG files.")
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    figure_case(args.output_dir, also_svg=args.svg)
    figure_overview(args.output_dir, also_svg=args.svg)
    print(f"Rendered Figures 1-2 into {args.output_dir}")


if __name__ == "__main__":
    main()
