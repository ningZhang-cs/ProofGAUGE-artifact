# ProofGAUGE

**Verified, but Maintainable? Measuring Repair Cost in Agentic Proof Engineering** *(ICSE 2027)*

[![ICSE 2027](https://img.shields.io/badge/ICSE-2027-235A8C?style=flat-square)](https://ningzhang-cs.github.io/ProofGAUGE-artifact/)
[![Project Website](https://img.shields.io/badge/Website-ProofGAUGE-2E6F56?style=flat-square)](https://ningzhang-cs.github.io/ProofGAUGE-artifact/)
[![Paper PDF](https://img.shields.io/badge/Paper-PDF-C05237?style=flat-square)](https://ningzhang-cs.github.io/ProofGAUGE-artifact/assets/pdfs/ProofGAUGE-paper.pdf)
[![License: MIT](https://img.shields.io/badge/License-MIT-475569?style=flat-square)](LICENSE)

**ProofGAUGE** is a controlled proof-evolution framework for measuring and predicting proof maintainability in agentic proof engineering across **Verus** (Rust SMT verification) and **Rocq** (interactive theorem proving). It compares verifier-accepted proof variants for the same obligation under shared maintenance events, validates repaired proofs with the verifier, and records proof-local edits (PLE) alongside agent token usage and elapsed repair time.

- **Project Page:** https://ningzhang-cs.github.io/ProofGAUGE-artifact/
- **Paper (PDF, incl. Supplementary Material):** https://ningzhang-cs.github.io/ProofGAUGE-artifact/assets/pdfs/ProofGAUGE-paper.pdf

## Installation

Requires Python 3.11 or newer. Run commands from the repository root:

```bash
python3 -m pip install -e ".[all]" -e ./engines/verus -e ./engines/rocq
```

For Verus stages, follow the [official installation instructions](https://github.com/verus-lang/verus/blob/main/INSTALL.md), install the release's required Rust toolchain, and set the executable path:

```bash
export VERUS_PATH="/absolute/path/to/verus-distribution/verus"
"$VERUS_PATH" --version
```

Rocq stages require Coq 8.18 and the selected projects' Coq dependencies. Activate the installed switch before running:

```bash
eval "$(opam env --switch=coq-8.18 --set-switch)"
coqc --version
```

Agent stages require the configured agent CLI (Codex CLI by default) to be installed and authenticated.

## Verifying Frozen Paper Results

No verifier installation or LLM API access is required to verify the frozen benchmark artifacts or reproduce the analysis tables and figures:

```bash
# Run all 275 frozen consistency and lineage checks
proofgauge verify-paper-results

# Reconstruct Verus PLE and Rocq labels/features directly from archived repair files
proofgauge rebuild-paper-lineage --output-dir runs/lineage

# Reproduce the Figure 1 running example (CommitMask::set, 0 vs 20 PLE)
proofgauge reproduce-figure1
```

## Data Layout

Start with [data/frozen/proofgauge-v1/manifest.json](data/frozen/proofgauge-v1/manifest.json) for the full dataset and result index.

| Path | Contents |
| --- | --- |
| `data/frozen/verus/main_run/` | Verus proof pairs, events, repairs, and provenance (227 complete tasks; 485 primary comparisons) |
| `data/frozen/rocq/` | Rocq candidate proofs, events, repairs, and labels (240 complete tasks; 678 primary comparisons) |
| `data/frozen/paper-results/features/` | Pre-repair structural feature views (485 Verus, 678 Rocq) |
| `data/frozen/paper-results/` | Model comparisons, uncertainty, feature diagnostics, repeated repairs, agent sensitivity, and real-commit transfer |

## Analysis & Figure Reproduction

Extract pre-repair features, run the 10×5 task-held-out model comparison, and compute clustered uncertainty intervals (pass `--feature-dir data/frozen/paper-results/features` to use the frozen features directly):

```bash
python3 tools/paper/build_feature_views.py --output-dir runs/features

python3 tools/paper/endpoint_model_comparison.py \
  --feature-dir runs/features \
  --output-dir runs/model-comparison \
  --repeats 10 --folds 5

python3 tools/paper/table2_uncertainty.py \
  --predictions runs/model-comparison/endpoint_model_predictions.csv \
  --output-dir runs/uncertainty

python3 tools/paper/run_feature_view_diagnostics.py --verify
python3 tools/paper/check_cost_sensitivity.py --verify
```

Regenerate all paper figures (Figures 1–2 and Figures 3–8):

```bash
python3 tools/paper/make_fig_case_overview.py runs/paper-figures
python3 tools/paper/plot_paper_figures.py --output-dir runs/paper-figures
```

## Running New Benchmark Pipelines

Inspect and run the smoke configuration:

```bash
proofgauge show --config configs/proofgauge-smoke.yaml
proofgauge run --config configs/proofgauge-smoke.yaml --dry-run
proofgauge run --config configs/proofgauge-smoke.yaml
```

Use `--stage verus-smoke` or `--stage rocq-smoke` to run one ecosystem.

For full Verus runs, use `configs/proofgauge-paper-verus.yaml` (rebuilt from VeruSAGE-Bench via `engines/verus/scripts/run_verusage_full_849_dataset.py --stage prepare --source-root <path> --overwrite-benchmark`). For full Rocq runs across the 17 CoqStoq repositories listed in [data/frozen/rocq/source_manifest.json](data/frozen/rocq/source_manifest.json):

```bash
python3 engines/rocq/scripts/prepare_coqstoq_multi_project_agent_dataset.py \
  --source-root /absolute/path/to/unity-test-repos --paper-projects --output runs/rocq-input
proofgauge run --config configs/proofgauge-paper-rocq.yaml --dry-run
proofgauge run --config configs/proofgauge-paper-rocq.yaml
```

Both paper presets run `gpt-6.1-terra` with high reasoning effort under a unified 300-second per-attempt repair budget (permitting retries only on transient network/rate-limit errors, logged in `*.attempts.json`).

### YAML DSL Shape

Each YAML config declares a default agent and a list of stages (language-specific engines live under `engines/`):

```yaml
name: proofgauge-smoke
agent:
  type: codex-cli
  model: gpt-6.1-terra
  reasoning_effort: high
  label: codex-gpt61terra
stages:
  - id: verus-smoke
    ecosystem: verus
    command: smoke
    options:
      samples: 2
      parallel: 1
  - id: rocq-smoke
    ecosystem: rocq
    command: smoke
```

Alternate repair models (such as `gpt-6.2-sol`) can be configured by updating the `agent.model` and `agent.label` fields.

## Citation

If you use ProofGAUGE or its frozen benchmark data, please cite:

```bibtex
@inproceedings{zhang2027proofgauge,
  title     = {Verified, but Maintainable? Measuring Repair Cost in Agentic Proof Engineering},
  author    = {Zhang, Ning and Di, Nongyu and Li, Zenan and Yao, Yuan and Chen, Taolue and Ma, Xiaoxing},
  booktitle = {Proceedings of the 49th IEEE/ACM International Conference on Software Engineering (ICSE)},
  year      = {2027}
}
```
