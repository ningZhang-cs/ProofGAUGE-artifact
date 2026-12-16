# ProofGAUGE

ProofGAUGE measures proof maintainability in Verus and Rocq. The controlled benchmark compares verifier-accepted proofs under shared maintenance events and records the cost of repairing them.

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

Agent stages require the configured agent CLI, Codex CLI by default, to be installed and authenticated.

## Running the Project

Inspect the smoke configuration and preview its commands:

```bash
proofgauge show --config configs/proofgauge-smoke.yaml
proofgauge run --config configs/proofgauge-smoke.yaml --dry-run
```

Run the smoke stages:

```bash
proofgauge run --config configs/proofgauge-smoke.yaml
```

Use `--stage verus-smoke` or `--stage rocq-smoke` to run one ecosystem. Rocq smoke verifies two fixed proofs and fails if either cannot be verified; outputs go to `runs/smoke/rocq-smoke/`.

For larger Verus runs, use `configs/proofgauge-paper-verus.yaml` with the bundled benchmark. To rebuild it from VeruSAGE-Bench, pass `--source-root` and `--overwrite-benchmark` to `engines/verus/scripts/run_verusage_full_849_dataset.py --stage prepare`.

For Rocq, prepare tasks from local CoqStoq `unity-test-repos` sources, then run proof generation, event generation and repair:

```bash
python3 engines/rocq/scripts/prepare_coqstoq_multi_project_agent_dataset.py \
  --source-root /absolute/path/to/unity-test-repos --paper-projects --output runs/rocq-input
proofgauge run --config configs/proofgauge-paper-rocq.yaml --dry-run
proofgauge run --config configs/proofgauge-paper-rocq.yaml
```

The paper preset reads the 17 project names, load paths, and task metadata from [the Rocq source manifest](data/frozen/rocq/source_manifest.json). It targets 240 complete tasks with one event per change type (4 balanced events per task) and allows one completion round. The 678 primary comparisons cover 234 tasks across all 17 CoqStoq projects. For a custom pool, use `--projects` and adjust `target_complete_tasks` in the YAML. Without a project option, preparation uses ZFC, Bertrand and Huffman. Outputs go to `runs/paper-rocq/`.

For new runs, the paper presets use `gpt-6.1-terra` with high Codex reasoning effort and allow 300 seconds per agent attempt symmetrically across both Verus and Rocq. An explicit transient network/rate-limit interruption permits retries in the same workspace with a fresh 300-second limit. Each `*.attempts.json` log records the attempts, exit codes, durations and retry reason.



Check frozen results or reconstruct labels directly from archived artifacts using the unified PLE implementation.

```bash
proofgauge verify-paper-results
proofgauge rebuild-paper-lineage --output-dir runs/lineage
```

## Data

Start with [data/frozen/proofgauge-v1/manifest.json](data/frozen/proofgauge-v1/manifest.json) for the dataset and result index.

| Path | Contents |
| --- | --- |
| `data/frozen/verus/main_run/` | Verus proof pairs, events, repairs and provenance |
| `data/frozen/rocq/` | Rocq candidate proofs, events, repairs and labels |
| `data/frozen/paper-results/features/` | Primary prediction inputs (485 Verus, 678 Rocq) |
| `data/frozen/paper-results/` | Model comparisons, uncertainty and feature diagnostics |

## Analysis Commands

Figure 1 reproduces the `MA__commit_mask__impl__set` running example directly from the canonical primary Verus run (0 vs 20 PLE lines).

```bash
proofgauge reproduce-figure1
```

Extract features from the supplied primary datasets:

```bash
python3 tools/paper/build_feature_views.py --output-dir runs/features
```

Evaluate models on the extracted features, then compute uncertainty from the predictions. To use the frozen inputs directly, set `--feature-dir data/frozen/paper-results/features`.

```bash
python3 tools/paper/endpoint_model_comparison.py \
  --feature-dir runs/features \
  --output-dir runs/model-comparison \
  --repeats 10 --folds 5

python3 tools/paper/table2_uncertainty.py \
  --predictions runs/model-comparison/endpoint_model_predictions.csv \
  --output-dir runs/uncertainty
```

Reproduce Figures 3--8 directly from the frozen paper results:

```bash
python3 tools/paper/plot_paper_figures.py --output-dir runs/paper-figures
```



## DSL Shape

Each YAML config declares a default agent and a list of stages:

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

The top-level `proofgauge` command is the public entry point; language-specific scripts remain inside `engines/` for maintainability.

To run the same DSL with Claude Code, switch the top-level agent:

```yaml
agent:
  type: claude-code
  model: claude-sonnet-4-6
  label: claude-sonnet-4-6
```
