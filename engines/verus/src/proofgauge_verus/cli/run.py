from __future__ import annotations


import click


@click.command(help="Run an experiment from a YAML config or CLI arguments.")
@click.option(
    "--config", "-c",
    type=click.Path(exists=True),
    help="Path to experiment YAML config file.",
)
@click.option("--name", "-n", help="Experiment name (overrides config).")
@click.option(
    "--skills-config", "-s",
    type=click.Choice([
        "none",
        "full",
        "docs_only",
        "tools_only",
        "ver_success_first",
        "ver_efficiency_first",
        "maintainable_prove",
        "proof_maintenance",
    ]),
    help="Skills configuration (overrides config).",
)
@click.option("--tasks-dir", "-t", help="Tasks directory (overrides config).")
@click.option("--model", "-m", help="Model to use (overrides config).")
@click.option(
    "--agent", "-a",
    type=click.Choice(["codex-cli", "claude-code", "opencode"]),
    help="Agent type.",
)
@click.option("--parallel", "-p", type=int, help="Parallel workers.")
@click.option("--timeout", type=int, help="Per-task timeout in seconds.")
@click.option("--force", "-f", is_flag=True, help="Re-run all tasks.")
@click.option("--verus-path", help="Path to verus binary.")
def run(
    config: str | None,
    name: str | None,
    skills_config: str | None,
    tasks_dir: str | None,
    model: str | None,
    agent: str | None,
    parallel: int | None,
    timeout: int | None,
    force: bool,
    verus_path: str | None,
) -> None:
    from proofgauge_verus.core.paths import engine_root
    from proofgauge_verus.core.config import AgentConfig, ExperimentConfig, VerusConfig
    from proofgauge_verus.runner.experiment_runner import ExperimentRunner

    project_root = engine_root()

    defaults = {
        "claude-code": "claude-sonnet-4-6",
        "opencode": "openrouter/deepseek/deepseek-v4-flash",
    }
    if config:
        exp_config = ExperimentConfig.from_yaml(config)

        if name:
            exp_config.name = name
        if skills_config:
            exp_config.skills_config = skills_config
        if tasks_dir:
            exp_config.tasks_dir = tasks_dir
        if model:
            exp_config.agent.model = model
        if agent:
            if agent != exp_config.agent.type and not model:
                exp_config.agent.model = defaults.get(agent, "gpt-5.5")
            exp_config.agent.type = agent
        if parallel is not None:
            exp_config.parallel = parallel
        if timeout is not None:
            exp_config.task_timeout_seconds = timeout
        if force:
            exp_config.force = True
        if verus_path:
            exp_config.verus.path = verus_path
    else:
        if not name:
            click.echo("Error: --name is required when not using --config", err=True)
            raise SystemExit(1)

        agent_type = agent or "codex-cli"
        exp_config = ExperimentConfig(
            name=name,
            skills_config=skills_config or "none",
            tasks_dir=tasks_dir or "benchmarks/verusage-maintainability-sampled-100",
            agent=AgentConfig(
                type=agent_type,
                model=model or defaults.get(agent_type, "gpt-5.5"),
            ),
            verus=VerusConfig(path=verus_path),
            parallel=parallel or 5,
            task_timeout_seconds=timeout or 300,
            force=force,
        )

    runner = ExperimentRunner.from_config(exp_config, project_root)
    summary = runner.run(project_root)

    total = summary.get("total", 0)
    solved = summary.get("solved", 0)
    rate = summary.get("solved_rate", 0)
    click.echo(f"\nSolved: {solved}/{total} ({rate:.1%})")
