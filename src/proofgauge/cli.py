from __future__ import annotations

import json
import sys
from dataclasses import asdict
from pathlib import Path

import click

from . import __version__
from .config import load_config
from .lineage import write_rebuild_outputs
from .paper_results import reproduce_figure1, verify
from .runner import ProofGaugeRunner


@click.group(help="Run the ProofGAUGE proof-evolution gym from a YAML DSL config.")
@click.version_option(version=__version__, prog_name="proofgauge")
def cli() -> None:
    pass


@cli.command("run", help="Run a configured gym pipeline.")
@click.option(
    "--config",
    "config_path",
    required=True,
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
)
@click.option("--stage", "stage_id", default=None, help="Run only one enabled stage id.")
@click.option("--dry-run", is_flag=True, help="Print commands without executing them.")
def run_config(config_path: Path, stage_id: str | None, dry_run: bool) -> None:
    config = load_config(config_path)
    ProofGaugeRunner(_repo_root()).run(config, dry_run=dry_run, stage_id=stage_id)


@cli.command("show", help="Print the normalized YAML config.")
@click.option(
    "--config",
    "config_path",
    required=True,
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
)
def show_config(config_path: Path) -> None:
    config = load_config(config_path)
    click.echo(json.dumps(asdict(config), indent=2, default=str))


@cli.command("reproduce-figure1", help="Compare the saved Figure 1 and main-run repairs offline.")
def figure1() -> None:
    root = _repo_root()
    sys.path.insert(0, str(root / "engines/verus/src"))
    try:
        click.echo(reproduce_figure1(root))
    except (OSError, ValueError, KeyError, ImportError) as exc:
        raise click.ClickException(str(exc)) from exc
    finally:
        sys.path.pop(0)


@cli.command(
    "verify-paper-results",
    help="Verify frozen artifacts against the paper-facing result numbers.",
)
@click.option("--json-output", "json_output", is_flag=True, help="Emit machine-readable JSON.")
def verify_paper_results(json_output: bool) -> None:
    result = verify(_repo_root())
    if json_output:
        click.echo(json.dumps(result, indent=2))
    else:
        summary = result["summary"]
        status = "OK" if result["ok"] else "FAILED"
        click.echo(result["scope"])
        click.echo(
            f"{status}: {summary['passed']}/{summary['total']} frozen paper-result checks passed."
        )
        for check in result["checks"]:
            marker = "ok" if check["ok"] else "FAIL"
            click.echo(
                f"[{marker}] {check['name']}: expected={check['expected']} actual={check['actual']}"
            )
    if not result["ok"]:
        raise SystemExit(1)


@cli.command(
    "rebuild-paper-lineage",
    help="Rebuild submitted Verus PLE and Rocq labels/features from retained repair files.",
)
@click.option(
    "--output-dir",
    type=click.Path(file_okay=False, path_type=Path),
    default=Path("runs/paper-lineage-rebuild"),
    show_default=True,
)
def rebuild_paper_lineage(output_dir: Path) -> None:
    root = _repo_root()
    target = output_dir if output_dir.is_absolute() else root / output_dir
    summary = write_rebuild_outputs(root, target)
    click.echo(json.dumps({"output_dir": str(target), "summary": summary}, indent=2))


def _repo_root() -> Path:
    current = Path.cwd().resolve()
    for parent in [current, *current.parents]:
        if (parent / "pyproject.toml").is_file() and (parent / "src" / "proofgauge").is_dir():
            return parent
    return current


if __name__ == "__main__":
    cli()
