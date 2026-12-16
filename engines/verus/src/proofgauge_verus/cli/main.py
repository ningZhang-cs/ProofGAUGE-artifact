from __future__ import annotations

import click

from proofgauge_verus import __version__
from proofgauge_verus.cli.maintainability import maintainability
from proofgauge_verus.cli.run import run


@click.group(
    help="Generate, verify and compare Verus proofs.",
)
@click.version_option(version=__version__, prog_name="proofgauge-verus")
def cli() -> None:
    pass


cli.add_command(maintainability)
cli.add_command(run)


if __name__ == "__main__":
    cli()
