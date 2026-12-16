from __future__ import annotations

import json
import math
import os
import re
import signal
import subprocess
import time
from collections.abc import Callable
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

MAX_ATTEMPT_SECONDS = 300
NETWORK_ERRORS = {
    "connection_reset": r"\beconnreset\b|\bconnection (?:was )?reset\b",
    "disconnected": (
        r"\bstream disconnected before completion\b|\bstream (?:was )?disconnected\b"
        r"|\bconnection (?:was )?(?:closed unexpectedly|aborted by peer)\b"
        r"|\bserver disconnected\b|\bnetwork (?:connection )?(?:was )?(?:lost|disconnected)\b"
        r"|\bsocket hang up\b|\bremote end closed connection without response\b"
    ),
    "unreachable": r"\b(?:enetunreach|ehostunreach|enetdown)\b|\bnetwork is (?:unreachable|down)\b|\bno route to host\b",
    "dns_interrupted": r"\beai_again\b|\btemporary failure in name resolution\b",
    "rate_limited": r"\b(?:rate limit|too many requests|429|overloaded|temporarily unavailable|502|503)\b",
}
NON_RETRYABLE = re.compile(
    r"\b(?:timeout|timed out|etimedout|deadline exceeded|cancelled|canceled|unauthorized"
    r"|forbidden|insufficient quota|authentication failed|invalid api key|permission denied"
    r"|HTTP(?:/\d(?:\.\d)?)?\s+4(?:01|03|04|08)\b|\b(?:401|403|408)\b)",
    re.I,
)
MAX_RETRY_ATTEMPTS = 4


def _tail(path: Path) -> str:
    if not path.is_file():
        return ""
    with path.open("rb") as stream:
        stream.seek(max(0, path.stat().st_size - 16384))
        return stream.read().decode("utf-8", errors="replace").strip()


def network_failure(stdout: Path, stderr: Path) -> str | None:
    error = _tail(stderr)
    lines = error.splitlines()
    diagnostic = lines[-1] if lines else ""
    output = _tail(stdout)
    if output:
        try:
            event = json.loads(output.splitlines()[-1])
        except ValueError:
            event = None
        if isinstance(event, dict) and (
            event.get("type") in ("error", "turn.failed") or event.get("is_error") is True
        ):
            diagnostic += " " + str(event.get("error") or event.get("result") or event.get("message") or "")
    if NON_RETRYABLE.search(diagnostic):
        return None
    for reason, pattern in NETWORK_ERRORS.items():
        if re.search(pattern, diagnostic, re.I):
            return reason
    return None


@dataclass(frozen=True)
class Execution:
    exit_code: int
    attempts: list[dict]

    @property
    def elapsed_seconds(self) -> float:
        return sum(item["elapsed_seconds"] for item in self.attempts)


def attempts_path(stream: Path) -> Path:
    return stream.with_name(stream.name + ".attempts.json")


def read_attempts(stream: Path) -> list[dict]:
    path = attempts_path(stream)
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else []


def within_budget(attempts: list[dict], elapsed: float | None, budget: int) -> bool:
    if elapsed is None or not math.isfinite(elapsed) or elapsed < 0:
        return False
    if not attempts:
        return elapsed <= budget
    if not (1 <= len(attempts) <= MAX_RETRY_ATTEMPTS):
        return False
    for prev in attempts[:-1]:
        if not (
            prev.get("retry") is True
            and prev.get("exit_code", 0) > 0
            and prev.get("network_error") in NETWORK_ERRORS
        ):
            return False
    return (
        not attempts[-1].get("retry")
        and all(not a["timed_out"] and 0 <= a["elapsed_seconds"] <= a["timeout_seconds"] <= budget
            for a in attempts)
        and math.isclose(elapsed, sum(a["elapsed_seconds"] for a in attempts), abs_tol=1e-6)
    )


def run_with_network_retry(
    run_once: Callable[[int], int],
    *,
    stdout: Path,
    stderr: Path,
    timeout: int,
    last_message: Path | None = None,
    cancelled: Callable[[], bool] | None = None,
) -> Execution:
    if not 0 < timeout <= MAX_ATTEMPT_SECONDS:
        raise ValueError("Agent timeout must be between 1 and 300 seconds per attempt")
    attempts = []
    stdout.parent.mkdir(parents=True, exist_ok=True)
    stderr.parent.mkdir(parents=True, exist_ok=True)
    for number in range(1, MAX_RETRY_ATTEMPTS + 1):
        if cancelled and cancelled():
            return Execution(-1, attempts)
        started_at = datetime.now(timezone.utc).isoformat()
        started = time.monotonic()
        try:
            code = run_once(timeout)
        except subprocess.TimeoutExpired:
            code = -1
        elapsed = time.monotonic() - started
        if cancelled and cancelled():
            code = -1
        timed_out = code in (-1, 124, 137, 143) or elapsed > timeout
        reason = network_failure(stdout, stderr) if code > 0 and not timed_out else None
        retry = number < MAX_RETRY_ATTEMPTS and reason is not None
        attempt = {
            "attempt": number,
            "started_at": started_at,
            "timeout_seconds": timeout,
            "elapsed_seconds": elapsed,
            "exit_code": code,
            "timed_out": timed_out,
            "network_error": reason,
            "retry": retry,
        }
        for label, path in (("stdout", stdout), ("stderr", stderr), ("last_message", last_message)):
            if path and path.is_file():
                if retry:
                    path = path.replace(path.with_name(f"{path.name}.attempt{number}"))
                attempt[label] = path.name
        attempts.append(attempt)
        attempts_path(stdout).write_text(json.dumps(attempts, indent=2) + "\n", encoding="utf-8")
        if not retry:
            return Execution(-1 if timed_out else code, attempts)
        backoff = min(5 * (2 ** (number - 1)), 30) if reason == "rate_limited" else 2 * number
        time.sleep(backoff)
    raise AssertionError("Unexpected additional agent attempt")


def run_agent_command(
    command: list[str], *, workdir: Path, stdout: Path, stderr: Path, timeout: int,
    last_message: Path, prompt: str | None = None, env: dict[str, str] | None = None,
) -> Execution:
    def run_once(limit: int) -> int:
        with stdout.open("w") as out, stderr.open("w") as err:
            popen_kwargs: dict = dict(
                cwd=workdir,
                text=True,
                stdout=out,
                stderr=err,
                env=env,
                start_new_session=True,
                stdin=subprocess.PIPE if prompt is not None else subprocess.DEVNULL,
            )
            proc = subprocess.Popen(command, **popen_kwargs)
            try:
                proc.communicate(input=prompt, timeout=limit)
                return proc.returncode
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except OSError:
                    proc.kill()
                try:
                    proc.communicate(timeout=5)
                except Exception:
                    pass
                err.write(f"\nTimed out after {limit}s\n")
                return -1

    return run_with_network_retry(
        run_once, stdout=stdout, stderr=stderr, timeout=timeout, last_message=last_message
    )
