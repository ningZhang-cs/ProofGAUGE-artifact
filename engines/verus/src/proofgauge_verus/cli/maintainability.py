from __future__ import annotations

from pathlib import Path

import click

from proofgauge_verus.core.paths import engine_root
from proofgauge_verus.analysis.maintainability_metrics import (
    DEFAULT_PAIR_DATASET,
    DEFAULT_VERUSAGE_SAMPLED_100,
    build_verusage_maintainability_sampled_100,
    recompute_pair_dataset_metrics,
)
from proofgauge_verus.analysis.maintainability_rq import (
    DEFAULT_RQ_DATASET,
    DEFAULT_RQ_OUTPUT,
    ClaudePreferenceJudge,
    HeuristicPreferenceJudge,
    PairBuildConfig,
    RQ1RunConfig,
    RQ1SampleRunner,
    RQ1CandidateCompletionConfig,
    RQ1CandidateCompletionRunner,
    RQ1VariantCollector,
    RQ2CorrelationAnalyzer,
    RQ2JudgeRunner,
    RQ2PairBuilder,
    RQ2RepairRunner,
    RQ2StabilityRunner,
    select_candidate_completion_tasks,
)
from proofgauge_verus.analysis.maintenance_events import (
    DEFAULT_EVENT_REPAIR_OUTPUT,
    DEFAULT_MAINTENANCE_EVENTS_OUTPUT,
    AgentMaintenanceEventGenerator,
    MaintenanceEventGenerationConfig,
    MaintenanceEventRepairConfig,
    MaintenanceEventRepairRunner,
)
from proofgauge_verus.analysis.verus_runner import VerusRunner


def _agent_model(agent_type: str, model: str | None) -> str:
    return model or {
        "claude-code": "claude-sonnet-4-6",
        "opencode": "openrouter/deepseek/deepseek-v4-flash",
    }.get(agent_type, "gpt-5.5")


def reasoning_option(fn):
    return click.option(
        "--reasoning-effort", type=click.Choice(["low", "medium", "high", "xhigh"]),
        default="high", show_default=True, help="Codex reasoning effort."
    )(fn)


AGENT_CHOICES = ["codex-cli", "claude-code", "opencode"]


@click.group(help="Build paired proof maintainability datasets and compute metrics.")
def maintainability() -> None:
    pass


@maintainability.command(
    "build-verusage-sampled-100",
    help="Build the official 100-task VeruSAGE-Bench maintainability benchmark.",
)
@click.option(
    "--source-root",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    required=True,
    help="Path to the VeruSAGE-Bench directory containing tasks.jsonl.",
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=DEFAULT_VERUSAGE_SAMPLED_100,
    show_default=True,
    help="Benchmark directory to write.",
)
@click.option(
    "--overwrite",
    is_flag=True,
    help="Delete and rebuild the output directory if it already exists.",
)
def build_verusage_sampled_100(
    source_root: Path,
    output_dir: Path,
    overwrite: bool,
) -> None:
    manifest = build_verusage_maintainability_sampled_100(
        source_root=source_root,
        output_dir=output_dir,
        overwrite=overwrite,
    )
    summary = manifest["quality_summary"]
    click.echo(f"Benchmark written to: {output_dir}")
    click.echo(f"Tasks: {summary.get('total_tasks', 0)}")
    click.echo(f"Project counts: {summary.get('project_counts', {})}")
    click.echo(
        "Avg ground-truth proof burden: "
        f"{summary.get('avg_ground_truth_proof_burden_score', 0):.2f}"
    )
    click.echo(
        "Avg ground-truth dependency proxy: "
        f"{summary.get('avg_ground_truth_dependency_proxy_score', 0):.2f}"
    )


@maintainability.command("rq1-run-samples", help="Run repeated Baseline-Prove samples for RQ1.")
@click.option(
    "--dataset-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=DEFAULT_RQ_DATASET,
    show_default=True,
    help="Benchmark directory with raw tasks.",
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq1",
    show_default=True,
    help="RQ output directory.",
)
@click.option("--samples", type=int, default=3, show_default=True)
@click.option(
    "--agent",
    "agent_type",
    type=click.Choice(AGENT_CHOICES),
    default="codex-cli",
    show_default=True,
)
@click.option(
    "--model",
    type=str,
    default=None,
    help="Agent model override.",
)
@click.option(
    "--output-model-label",
    type=str,
    default="codex-gpt55",
    show_default=True,
    help="Stable result-directory label.",
)
@reasoning_option
@click.option("--task-timeout", type=click.IntRange(min=1), default=300, show_default=True)
@click.option("--verus-timeout", type=int, default=90, show_default=True)
@click.option("--parallel", type=int, default=1, show_default=True)
@click.option("--task-limit", type=int, default=None)
@click.option("--task-name", type=str, default=None)
@click.option("--verus-path", type=str, default=None)
def rq1_run_samples(
    dataset_dir: Path,
    output_dir: Path,
    samples: int,
    agent_type: str,
    model: str | None,
    reasoning_effort: str,
    output_model_label: str,
    task_timeout: int,
    verus_timeout: int,
    parallel: int,
    task_limit: int | None,
    task_name: str | None,
    verus_path: str | None,
) -> None:
    project_root = engine_root()
    manifest = RQ1SampleRunner(project_root).run(
        RQ1RunConfig(
            dataset_dir=_relative_to_root(dataset_dir, project_root),
            output_dir=_inside_root(output_dir, project_root),
            samples=samples,
            agent_type=agent_type,
            model=_agent_model(agent_type, model),
            reasoning_effort=reasoning_effort if agent_type.startswith("codex") else None,
            output_model_label=output_model_label,
            task_timeout_seconds=task_timeout,
            verus_timeout_seconds=verus_timeout,
            parallel=parallel,
            task_limit=task_limit,
            task_name=task_name,
            verus_path=verus_path,
        )
    )
    click.echo(f"RQ1 sample runs written under: {manifest['name']}")
    click.echo(f"Result dirs: {len(manifest['result_dirs'])}")


@maintainability.command(
    "rq1-collect",
    help="Collect RQ1 variants and within-task variance summaries.",
)
@click.option(
    "--runs-manifest",
    type=click.Path(dir_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq1/rq1_runs.json",
    show_default=True,
    help="Manifest from rq1-run-samples.",
)
@click.option(
    "--result-dir",
    "result_dirs",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    multiple=True,
    help="Result directory to collect. Can be repeated; overrides runs manifest.",
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq1",
    show_default=True,
)
def rq1_collect(
    runs_manifest: Path,
    result_dirs: tuple[Path, ...],
    output_dir: Path,
) -> None:
    if result_dirs:
        resolved_result_dirs = list(result_dirs)
    else:
        manifest = _read_json(runs_manifest)
        resolved_result_dirs = [Path(path) for path in manifest.get("result_dirs", [])]
    payload = RQ1VariantCollector().collect(
        resolved_result_dirs,
        _inside_root(output_dir, engine_root()),
    )
    summary = payload["summary"]
    click.echo(f"Variants: {summary['total_variants']}")
    click.echo(f"Verified variants: {summary['verified_variants']}")
    click.echo(
        "Tasks with >=2 verified variants: "
        f"{summary['tasks_with_two_or_more_verified_variants']}"
    )


@maintainability.command(
    "rq1-complete-candidates",
    help="Complete candidate pools for selected tasks and refresh the existing artifact.",
)
@click.option(
    "--dataset-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=DEFAULT_RQ_DATASET,
    show_default=True,
    help="Original benchmark directory with raw tasks.",
)
@click.option(
    "--output-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq1",
    show_default=True,
    help="Existing RQ1 output directory to append into.",
)
@click.option(
    "--task-name",
    "task_names",
    multiple=True,
    help="Explicit task stem/name to rerun. Can be repeated.",
)
@click.option(
    "--auto-target/--no-auto-target",
    default=True,
    show_default=True,
    help="Automatically select tasks with too few unique verified variants.",
)
@click.option("--max-targets", type=int, default=8, show_default=True)
@click.option("--min-unique-verified", type=int, default=2, show_default=True)
@click.option("--samples", type=int, default=1, show_default=True)
@click.option(
    "--agent",
    "agent_type",
    type=click.Choice(AGENT_CHOICES),
    default="codex-cli",
    show_default=True,
)
@click.option(
    "--model",
    type=str,
    default=None,
    help="Agent model override.",
)
@click.option(
    "--output-model-label",
    type=str,
    default="codex-gpt55",
    show_default=True,
    help="Stable result-directory label.",
)
@reasoning_option
@click.option("--task-timeout", type=click.IntRange(min=1), default=300, show_default=True)
@click.option("--verus-timeout", type=int, default=90, show_default=True)
@click.option("--parallel", type=int, default=1, show_default=True)
@click.option("--verus-path", type=str, default=None)
@click.option(
    "--run-label",
    type=str,
    default=None,
    help="Optional stable label for this candidate-generation job.",
)
@click.option(
    "--dry-run",
    is_flag=True,
    help="Only print selected tasks; do not launch agents.",
)
def rq1_complete_candidates(
    dataset_dir: Path,
    output_dir: Path,
    task_names: tuple[str, ...],
    auto_target: bool,
    max_targets: int,
    min_unique_verified: int,
    samples: int,
    agent_type: str,
    model: str | None,
    reasoning_effort: str,
    output_model_label: str,
    task_timeout: int,
    verus_timeout: int,
    parallel: int,
    verus_path: str | None,
    run_label: str | None,
    dry_run: bool,
) -> None:
    project_root = engine_root()
    resolved_output_dir = _inside_root(output_dir, project_root)
    resolved_dataset_dir = _inside_root(dataset_dir, project_root)
    if not (resolved_output_dir / "rq1_runs.json").is_file():
        raise click.ClickException(
            f"Existing RQ1 manifest not found: {resolved_output_dir / 'rq1_runs.json'}"
        )
    if not (resolved_output_dir / "variants.json").is_file():
        raise click.ClickException(
            f"Existing RQ1 variants not found: {resolved_output_dir / 'variants.json'}"
        )
    if not (resolved_dataset_dir / "manifest.json").is_file():
        raise click.ClickException(
            f"Benchmark manifest not found: {resolved_dataset_dir / 'manifest.json'}"
        )

    selected_records: list[dict] = []
    selected_tasks = list(task_names)
    if auto_target:
        selected_records = select_candidate_completion_tasks(
            variants_path=resolved_output_dir / "variants.json",
            dataset_manifest_path=resolved_dataset_dir / "manifest.json",
            max_tasks=max_targets,
            min_unique_verified=min_unique_verified,
        )
        if not selected_tasks:
            selected_tasks = [str(record["task"]) for record in selected_records]

    if not selected_tasks:
        raise click.ClickException("No tasks selected for candidate completion.")

    click.echo("Tasks needing additional candidates:")
    if selected_records:
        record_by_task = {str(record["task"]): record for record in selected_records}
        for task in selected_tasks:
            record = record_by_task.get(task, {})
            click.echo(
                "- "
                f"{task}: unique_verified={record.get('unique_verified_count', '?')}, "
                f"verified={record.get('verified_count', '?')}, "
                f"score={float(record.get('score', 0)):.2f}"
            )
    else:
        for task in selected_tasks:
            click.echo(f"- {task}")

    if dry_run:
        click.echo("Dry run only; no agents launched.")
        return

    result = RQ1CandidateCompletionRunner(project_root).run(
        RQ1CandidateCompletionConfig(
            dataset_dir=_relative_to_root(dataset_dir, project_root),
            output_dir=resolved_output_dir,
            task_names=selected_tasks,
            samples=samples,
            agent_type=agent_type,
            model=_agent_model(agent_type, model),
            reasoning_effort=reasoning_effort if agent_type.startswith("codex") else None,
            output_model_label=output_model_label,
            task_timeout_seconds=task_timeout,
            verus_timeout_seconds=verus_timeout,
            parallel=parallel,
            verus_path=verus_path,
            run_label=run_label,
        )
    )
    summary = result["summary"]
    click.echo(f"New result dirs: {len(result['new_result_dirs'])}")
    click.echo(f"Variants: {summary['total_variants']}")
    click.echo(f"Verified variants: {summary['verified_variants']}")
    click.echo(
        "Tasks with >=2 verified variants: "
        f"{summary['tasks_with_two_or_more_verified_variants']}"
    )

@maintainability.command("rq2-build-pairs", help="Build blind same-task proof pairs for RQ2.")
@click.option(
    "--variants-path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq1/variants.json",
    show_default=True,
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-pairs",
    show_default=True,
)
@click.option("--max-pairs-per-task", type=click.IntRange(min=1), default=None)
def rq2_build_pairs(
    variants_path: Path,
    output_dir: Path,
    max_pairs_per_task: int | None,
) -> None:
    manifest = RQ2PairBuilder().build(
        PairBuildConfig(
            variants_path=variants_path,
            output_dir=_inside_root(output_dir, engine_root()),
            max_pairs_per_task=max_pairs_per_task,
        )
    )
    click.echo(f"Pairs: {manifest['pair_count']}")
    click.echo(f"Tasks with pairs: {manifest['tasks_with_pairs']}")


@maintainability.command("rq2-judge", help="Run blind preference judging for RQ2 pairs.")
@click.option(
    "--pairs-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-pairs",
    show_default=True,
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-judge",
    show_default=True,
)
@click.option(
    "--judge",
    "judge_kind",
    type=click.Choice(["heuristic", "claude"]),
    default="heuristic",
    show_default=True,
    help="Use heuristic for smoke tests; claude for real blind preference labels.",
)
@click.option("--model", type=str, default=None)
@click.option("--timeout", type=int, default=300, show_default=True)
@click.option("--limit", type=int, default=None)
@click.option("--parallel", type=int, default=1, show_default=True)
def rq2_judge(
    pairs_dir: Path,
    output_dir: Path,
    judge_kind: str,
    model: str | None,
    timeout: int,
    limit: int | None,
    parallel: int,
) -> None:
    project_root = engine_root()
    judge = (
        ClaudePreferenceJudge(project_root, model=model, timeout=timeout)
        if judge_kind == "claude"
        else HeuristicPreferenceJudge()
    )
    summary = RQ2JudgeRunner().run(
        pairs_dir,
        _inside_root(output_dir, project_root),
        judge,
        limit=limit,
        parallel=parallel,
    )
    click.echo(f"Judged pairs: {summary['pair_count']}")
    click.echo(f"Preference counts: {summary['preference_counts']}")


@maintainability.command("rq2-stability", help="Run repeated Verus checks for RQ2 stability signals.")
@click.option(
    "--pairs-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-pairs",
    show_default=True,
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-stability",
    show_default=True,
)
@click.option("--repeats", type=int, default=3, show_default=True)
@click.option("--timeout", type=int, default=90, show_default=True)
@click.option("--verus-path", type=str, default=None)
@click.option("--limit", type=int, default=None)
@click.option("--parallel", type=int, default=1, show_default=True)
def rq2_stability(
    pairs_dir: Path,
    output_dir: Path,
    repeats: int,
    timeout: int,
    verus_path: str | None,
    limit: int | None,
    parallel: int,
) -> None:
    project_root = engine_root()
    runner = VerusRunner(verus_path=verus_path, timeout=timeout)
    runner.find_verus(str(project_root))
    summary = RQ2StabilityRunner(runner).run(
        pairs_dir,
        _inside_root(output_dir, project_root),
        repeats=repeats,
        timeout=timeout,
        limit=limit,
        parallel=parallel,
    )
    click.echo(f"Stability records: {summary['record_count']}")
    click.echo(f"Pairs: {summary['pair_count']}")


@maintainability.command(
    "rq2-repair",
    help="Run controlled perturbation repair-cost experiments for RQ2.",
)
@click.option(
    "--pairs-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-pairs",
    show_default=True,
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-repair",
    show_default=True,
)
@click.option(
    "--agent",
    "agent_type",
    type=click.Choice(AGENT_CHOICES),
    default="codex-cli",
    show_default=True,
)
@click.option("--model", type=str, default=None)
@click.option("--verus-path", type=str, default=None)
@click.option("--task-timeout", type=click.IntRange(min=1), default=300, show_default=True)
@click.option("--limit", type=int, default=None)
def rq2_repair(
    pairs_dir: Path,
    output_dir: Path,
    agent_type: str,
    model: str | None,
    verus_path: str | None,
    task_timeout: int,
    limit: int | None,
) -> None:
    project_root = engine_root()
    summary = RQ2RepairRunner(project_root).run(
        pairs_dir,
        _inside_root(output_dir, project_root),
        agent_type=agent_type,
        model=_agent_model(agent_type, model),
        verus_path=verus_path,
        task_timeout=task_timeout,
        limit=limit,
    )
    click.echo(f"Repair attempts: {summary['repair_attempts']}")
    click.echo(f"Verified: {summary['verified']} ({summary['verified_rate']:.1%})")


@maintainability.command(
    "rq2-generate-events",
    help="Generate realistic RQ2 maintenance events and verified oracles.",
)
@click.option(
    "--variants-path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq1/variants.json",
    show_default=True,
    help="RQ1 variants.json containing verified proof variants.",
)
@click.option(
    "--dataset-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=DEFAULT_RQ_DATASET,
    show_default=True,
    help="Original raw benchmark task directory.",
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=DEFAULT_MAINTENANCE_EVENTS_OUTPUT,
    show_default=True,
)
@click.option("--events-per-task", type=int, default=2, show_default=True)
@click.option(
    "--agent",
    "agent_type",
    type=click.Choice(AGENT_CHOICES),
    default="codex-cli",
    show_default=True,
)
@click.option("--model", type=str, default=None)
@click.option("--verus-path", type=str, default=None)
@reasoning_option
@click.option("--task-timeout", type=click.IntRange(min=1), default=300, show_default=True)
@click.option("--verus-timeout", type=int, default=90, show_default=True)
@click.option("--task-limit", type=int, default=None)
@click.option("--task-name", type=str, default=None)
@click.option("--parallel", type=int, default=1, show_default=True)
@click.option(
    "--expose-reference-variant",
    is_flag=True,
    help=(
        "Debug only: expose one verified RQ1 proof variant to the event "
        "generator. Leave off for paper-quality variant-blind generation."
    ),
)
@click.option("--overwrite", is_flag=True)
def rq2_generate_events(
    variants_path: Path,
    dataset_dir: Path,
    output_dir: Path,
    events_per_task: int,
    agent_type: str,
    model: str | None,
    reasoning_effort: str,
    verus_path: str | None,
    task_timeout: int,
    verus_timeout: int,
    task_limit: int | None,
    task_name: str | None,
    parallel: int,
    expose_reference_variant: bool,
    overwrite: bool,
) -> None:
    project_root = engine_root()
    manifest = AgentMaintenanceEventGenerator(project_root).generate(
        MaintenanceEventGenerationConfig(
            variants_path=_inside_root(variants_path, project_root),
            dataset_dir=_inside_root(dataset_dir, project_root),
            output_dir=_inside_root(output_dir, project_root),
            events_per_task=events_per_task,
            agent_type=agent_type,
            model=_agent_model(agent_type, model),
            reasoning_effort=reasoning_effort if agent_type.startswith("codex") else None,
            verus_path=verus_path,
            task_timeout_seconds=task_timeout,
            verus_timeout_seconds=verus_timeout,
            parallel=parallel,
            task_limit=task_limit,
            task_name=task_name,
            expose_reference_variant=expose_reference_variant,
            overwrite=overwrite,
        )
    )
    summary = manifest["summary"]
    click.echo(f"Generated events: {summary['generated_events']}")
    click.echo(f"Valid events: {summary['valid_events']}")
    click.echo(f"Rejected events: {summary['rejected_events']}")


@maintainability.command(
    "rq2-repair-events",
    help="Run repair-cost trials using realistic maintenance events.",
)
@click.option(
    "--pairs-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-pairs",
    show_default=True,
)
@click.option(
    "--events-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=DEFAULT_MAINTENANCE_EVENTS_OUTPUT,
    show_default=True,
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=DEFAULT_EVENT_REPAIR_OUTPUT,
    show_default=True,
)
@click.option(
    "--agent",
    "agent_type",
    type=click.Choice(AGENT_CHOICES),
    default="codex-cli",
    show_default=True,
)
@click.option("--model", type=str, default=None)
@click.option("--verus-path", type=str, default=None)
@reasoning_option
@click.option("--task-timeout", type=click.IntRange(min=1), default=300, show_default=True)
@click.option("--verus-timeout", type=int, default=90, show_default=True)
@click.option("--pair-limit", type=int, default=None)
@click.option("--event-limit", type=int, default=None)
@click.option("--trial-limit", type=int, default=None)
@click.option("--parallel", type=int, default=1, show_default=True)
@click.option(
    "--expose-oracle",
    is_flag=True,
    help="Copy oracle_verified.rs into repair workspaces. Off for paper-quality runs.",
)
@click.option("--overwrite", is_flag=True)
def rq2_repair_events(
    pairs_dir: Path,
    events_dir: Path,
    output_dir: Path,
    agent_type: str,
    model: str | None,
    reasoning_effort: str,
    verus_path: str | None,
    task_timeout: int,
    verus_timeout: int,
    pair_limit: int | None,
    event_limit: int | None,
    trial_limit: int | None,
    parallel: int,
    expose_oracle: bool,
    overwrite: bool,
) -> None:
    project_root = engine_root()
    summary = MaintenanceEventRepairRunner(project_root).run(
        MaintenanceEventRepairConfig(
            pairs_dir=_inside_root(pairs_dir, project_root),
            events_dir=_inside_root(events_dir, project_root),
            output_dir=_inside_root(output_dir, project_root),
            agent_type=agent_type,
            model=_agent_model(agent_type, model),
            reasoning_effort=reasoning_effort if agent_type.startswith("codex") else None,
            verus_path=verus_path,
            task_timeout_seconds=task_timeout,
            verus_timeout_seconds=verus_timeout,
            parallel=parallel,
            pair_limit=pair_limit,
            event_limit=event_limit,
            trial_limit=trial_limit,
            expose_oracle=expose_oracle,
            overwrite=overwrite,
        )
    )
    click.echo(f"Repair attempts: {summary['repair_attempts']}")
    if "planned_trials" in summary:
        click.echo(f"Planned trials: {summary['planned_trials']}")
        click.echo(f"Executed trials: {summary.get('executed_trials', 0)}")
        click.echo(f"Skipped existing trials: {summary.get('skipped_existing_trials', 0)}")
    click.echo(f"Events: {summary['event_count']}")
    click.echo(f"Verified: {summary['verified']} ({summary['verified_rate']:.1%})")
    click.echo(
        "Consistency-verified: "
        f"{summary.get('consistent_verified', 0)} "
        f"({summary.get('consistent_verified_rate', 0):.1%})"
    )


@maintainability.command(
    "rq2-analyze",
    help="Analyze RQ2 metric correlations against external signals.",
)
@click.option(
    "--pairs-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-pairs",
    show_default=True,
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=f"{DEFAULT_RQ_OUTPUT}/verusage-sampled-100-rq2-analysis",
    show_default=True,
)
@click.option("--judgments-path", type=click.Path(dir_okay=False, path_type=Path))
@click.option("--stability-path", type=click.Path(dir_okay=False, path_type=Path))
@click.option("--repair-path", type=click.Path(dir_okay=False, path_type=Path))
def rq2_analyze(
    pairs_dir: Path,
    output_dir: Path,
    judgments_path: Path | None,
    stability_path: Path | None,
    repair_path: Path | None,
) -> None:
    analysis = RQ2CorrelationAnalyzer().analyze(
        pairs_dir,
        _inside_root(output_dir, engine_root()),
        judgments_path=judgments_path,
        stability_path=stability_path,
        repair_path=repair_path,
    )
    click.echo(f"Analyzed pairs: {analysis['pair_count']}")


@maintainability.command("metrics", help="Recompute metrics for an existing paired dataset.")
@click.argument(
    "dataset_dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    required=False,
    default=DEFAULT_PAIR_DATASET,
)
@click.option(
    "--verify",
    is_flag=True,
    help="Rerun Verus for low.rs and high.rs before writing metrics.",
)
@click.option("--verus-path", type=str, default=None, help="Path to the Verus binary.")
@click.option("--timeout", type=int, default=90, show_default=True, help="Verus timeout.")
def metrics(dataset_dir: Path, verify: bool, verus_path: str | None, timeout: int) -> None:
    summary = recompute_pair_dataset_metrics(
        dataset_dir=dataset_dir,
        verify=verify,
        verus_path=verus_path,
        timeout=timeout,
    )
    click.echo(f"Metrics written under: {dataset_dir}")
    click.echo(f"Pairs: {summary.get('pair_count', 0)}")
    click.echo(
        "Mean proof-line delta: "
        f"{summary.get('proof_lines_mean_delta', 0):.2f}"
    )


def _inside_root(path: Path, project_root: Path) -> Path:
    return path if path.is_absolute() else project_root / path


def _relative_to_root(path: Path, project_root: Path) -> Path:
    absolute = _inside_root(path, project_root).resolve()
    return absolute.relative_to(project_root.resolve())


def _read_json(path: Path) -> dict:
    import json

    return json.loads(path.read_text(encoding="utf-8"))
