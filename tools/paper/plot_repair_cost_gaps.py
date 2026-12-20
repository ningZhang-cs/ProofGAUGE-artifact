import argparse
import json
import math
from collections import Counter
from pathlib import Path
from statistics import mean, median

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[2]
FEATURES = ROOT / "data/frozen/paper-results/features"
ARMS = (("verus", "Verus", "#25669B", "#CADFEB"), ("rocq", "Rocq", "#AE5636", "#EFDBCD"))
FAMILIES = (
    "boundary-case-support",
    "contract-evolution",
    "exec-behavior-evolution",
    "representation-refactoring",
)


def render(output):
    output.mkdir(parents=True, exist_ok=True)
    fig, (curve, bars) = plt.subplots(
        1, 2, figsize=(7.4, 2.72), gridspec_kw={"width_ratios": (0.85, 1.15)}
    )
    fig.subplots_adjust(left=0.092, right=0.981, bottom=0.18, top=0.75, wspace=0.34)
    legend = []
    audit = {}
    for index, (arm, name, color, pale) in enumerate(ARMS):
        rows = json.loads((FEATURES / f"features_{arm}.json").read_text())["rows"]
        scores = [sorted((row["label_score_a"], row["label_score_b"])) for row in rows]
        ratios = [math.log((1 + hi) / (1 + lo)) for lo, hi in scores]
        counts = Counter(ratios)
        xs = sorted(counts)
        remaining = len(rows)
        shares = []
        for value in xs:
            shares.append(remaining / len(rows))
            remaining -= counts[value]
        curve.step([0, *xs, 4.2], [1, *shares, 0], where="pre", color=color, lw=1.05)
        mid = median(ratios)
        curve.vlines(mid, 0, 0.5, colors=color, linestyles=(0, (2, 2)), lw=0.8)
        curve.annotate(
            f"Median {mid:.2f}",
            (mid, 0.5),
            (4, 8 if index == 0 else -13),
            textcoords="offset points",
            color=color,
            fontsize=7.2,
            bbox=dict(facecolor="white", edgecolor="none", alpha=0.88, pad=0.35),
        )
        legend.append(Line2D([], [], color=color, lw=2, label=f"{name} (n = {len(rows)})"))
        audit[arm] = dict(rows=len(rows), min_log_ratio=xs[0], median_log_ratio=mid, families={})
        for pos, family in enumerate(FAMILIES):
            selected = [pair for row, pair in zip(rows, scores) if row["event_type"] == family]
            low, high = (mean(side) for side in zip(*selected))
            gap = high - low
            y = pos + (-0.19 if index == 0 else 0.19)
            bars.barh(y, low, height=0.32, color=pale)
            bars.barh(y, gap, left=low, height=0.32, color=color)
            bars.text(
                high + 0.22, y, f"+{gap:.1f}", ha="left", va="center", color=color, fontsize=7.4
            )
            audit[arm]["families"][family] = dict(
                rows=len(selected), lower=low, higher=high, gap=gap
            )
    for ax in (curve, bars):
        ax.spines[["top", "right"]].set_visible(False)
        ax.spines[["bottom", "left"]].set_color("#87939C")
        ax.tick_params(length=0, pad=3)
        ax.set_axisbelow(True)
    curve.grid(axis="both", color="#E3E9EE", lw=0.55)
    bars.grid(axis="x", color="#E3E9EE", lw=0.55)
    curve.set(
        xlim=(0, 4.2),
        ylim=(0, 1.035),
        xticks=range(5),
        xlabel="Log repair-cost ratio",
        ylabel="Fraction of primary comparisons",
    )
    curve.set_yticks([0, 0.25, 0.5, 0.75, 1], labels=["0", "0.25", "0.50", "0.75", "1.00"])
    curve.set_title("(a)  Repair-cost ratio distribution", loc="left", weight="bold", fontsize=8.5)
    bars.set_title("(b)  Repair cost by event family", loc="left", weight="bold", fontsize=8.5)
    bars.set(xlabel="Mean PLE (lines)", xlim=(0, 28), xticks=[0, 5, 10, 15, 20, 25], ylim=(3.53, -0.53))
    bars.set_yticks(range(4), labels=["Boundary", "Contract", "Behavior", "Repr."])
    fig.legend(
        handles=legend,
        loc="upper center",
        bbox_to_anchor=(0.5, 0.97),
        ncol=2,
        frameon=False,
        fontsize=7.6,
        handlelength=1.5,
    )
    for ext in ("pdf", "png"):
        fig.savefig(
            output / f"fig_cost_variance.{ext}", dpi=300, bbox_inches="tight", pad_inches=0.05
        )
    plt.close(fig)
    (output / "data-check.json").write_text(json.dumps(audit, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Plot Figure 3 from the primary comparisons, with no smoothing or binning.")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "output/figure3")
    with plt.rc_context({"font.size": 8, "pdf.fonttype": 42}):
        render(parser.parse_args().output_dir)
