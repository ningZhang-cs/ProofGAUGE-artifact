import argparse
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, Normalize


ROOT = Path(__file__).resolve().parents[2]
MODELS = [
    ("random_expected", "Random"), ("choose_fewer_proof_tokens", "Greedy"),
    ("prob_logistic_l2", "Logistic"), ("prob_random_forest", "RF clf."),
    ("prob_extra_trees", "ExtraTrees clf."), ("prob_hist_gradient_boosting", "HGB clf."),
    ("reg_ridge", "Ridge reg."), ("reg_random_forest", "RF reg."),
    ("reg_extra_trees", "ExtraTrees reg."), ("reg_hist_gradient_boosting", "HGB reg."),
]
ENDPOINTS = ("proof_local_edits", "agent_tokens", "elapsed_seconds")


def render(output):
    matrix = ROOT / "data/frozen/paper-results/model-comparison/endpoint_accuracy_auc_matrix.csv"
    with matrix.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    cells = {(r["arm"], r["model"], r["endpoint"]): float(r["auc"]) for r in rows}
    if len(cells) != len(rows):
        raise ValueError("Duplicate arm/model/endpoint in AUC matrix")
    low, high = .45, .80
    stops = [(.45, "#f1d5b4"), (.50, "#f5f7f9"), (.60, "#bad7ec"),
             (.70, "#5399c9"), (.80, "#155591")]
    cmap = LinearSegmentedColormap.from_list(
        "auc", [((value-low)/(high-low), color) for value,color in stops], N=512)
    norm = Normalize(low, high)
    output.mkdir(parents=True, exist_ok=True)
    with plt.rc_context({"font.family": "DejaVu Sans", "font.size": 8, "pdf.fonttype": 42}):
        fig = plt.figure(figsize=(7.55, 2.04))
        grid = fig.add_gridspec(1, 3, width_ratios=(3, 3, .09),
                                left=.135, right=.895, top=.89, bottom=.12, wspace=.12)
        for index, (arm, title) in enumerate((("verus", "(a) Verus"), ("rocq", "(b) Rocq"))):
            ax = fig.add_subplot(grid[index])
            values = [[cells[arm, model, endpoint] for endpoint in ENDPOINTS] for model, _ in MODELS]
            if not all(low <= value <= high for row in values for value in row):
                raise ValueError("Observed AUC outside plotted range")
            im = ax.imshow(values, norm=norm, cmap=cmap, aspect="auto")
            ax.set_title(title, loc="left", fontsize=9, weight="bold", pad=4)
            ax.set_xticks(range(3), labels=("PLE", "Tokens", "Seconds"))
            ax.set_yticks(range(10), labels=[name if index == 0 else "" for _,name in MODELS])
            ax.set_xticks([.5, 1.5], minor=True)
            ax.set_yticks([i + .5 for i in range(9)], minor=True)
            ax.grid(which="minor", color="white", linewidth=.8)
            ax.tick_params(which="both", length=0, pad=3)
            for spine in ax.spines.values():
                spine.set_visible(False)
            for y, row in enumerate(values):
                for x, value in enumerate(row):
                    ax.text(x, y, f"{value:.2f}", ha="center", va="center", fontsize=7.7,
                            color="white" if value >= .73 else "#132b40")
        bar = fig.colorbar(im, cax=fig.add_subplot(grid[2]), ticks=(.45,.50,.60,.70,.80))
        bar.set_ticklabels(("0.45", "0.50", "0.60", "0.70", "0.80"))
        bar.ax.set_title("AUC", fontsize=8, pad=5)
        bar.ax.axhline(.5, color="#556777", linewidth=.7)
        bar.ax.tick_params(labelsize=7, length=2, pad=3)
        bar.outline.set_visible(False)
        for ext in ("pdf", "png"):
            fig.savefig(output / f"fig_model_auc_matrix.{ext}", dpi=300,
                        bbox_inches="tight", pad_inches=.045)
        plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Render Figure 6 from the frozen, pooled held-out AUCs (no model fitting).")
    parser.add_argument("--output-dir", type=Path, default=ROOT/"output/figure6")
    render(parser.parse_args().output_dir)
