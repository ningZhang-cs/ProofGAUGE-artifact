from __future__ import annotations

import os
import shutil
import subprocess
import threading
import time
from dataclasses import asdict, dataclass
from pathlib import Path

_COQC_LIMIT = max(1, int(os.environ.get("PROOFGAUGE_VERIFIER_CONCURRENCY", "14")))
_COQC_SEMAPHORE = threading.BoundedSemaphore(_COQC_LIMIT)


@dataclass(frozen=True)
class RocqRunResult:
    command: list[str]
    verifier_available: bool
    success: bool | None
    elapsed_seconds: float | None
    stdout: str
    stderr: str

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


def require_coqc() -> str:
    executable = shutil.which("coqc")
    if executable is None:
        raise RuntimeError(
            'coqc not found on PATH. Activate Coq with '
            '`eval "$(opam env --switch=coq-8.18 --set-switch)"` '
            'and check `coqc --version`.'
        )
    return executable


def run_coqc(
    path: Path,
    *,
    coqc_args: list[str] | None = None,
    cwd: Path | None = None,
    timeout_seconds: int = 30,
) -> RocqRunResult:
    coqc = shutil.which("coqc")
    command = [coqc or "coqc", *(coqc_args or []), str(path)]
    if coqc is None:
        return RocqRunResult(
            command=command,
            verifier_available=False,
            success=None,
            elapsed_seconds=None,
            stdout="",
            stderr="coqc not found on PATH",
        )

    started = time.monotonic()
    try:
        with _COQC_SEMAPHORE:
            completed = subprocess.run(
                command,
                cwd=cwd or path.parent,
                stdin=subprocess.DEVNULL,
                check=False,
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
            )
    except subprocess.TimeoutExpired as exc:
        elapsed = time.monotonic() - started
        return RocqRunResult(
            command=command,
            verifier_available=True,
            success=False,
            elapsed_seconds=elapsed,
            stdout=_timeout_output_to_text(exc.stdout),
            stderr=(
                _timeout_output_to_text(exc.stderr)
                + f"\nTimed out after {timeout_seconds}s"
            ),
        )

    elapsed = time.monotonic() - started
    return RocqRunResult(
        command=command,
        verifier_available=True,
        success=completed.returncode == 0,
        elapsed_seconds=elapsed,
        stdout=completed.stdout,
        stderr=completed.stderr,
    )


def _timeout_output_to_text(output: str | bytes | None) -> str:
    if output is None:
        return ""
    if isinstance(output, bytes):
        return output.decode(errors="replace")
    return output
