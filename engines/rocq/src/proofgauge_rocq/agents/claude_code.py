from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from proofgauge.agent_retry import run_agent_command
from proofgauge_rocq.agents.base import AgentRunResult
from proofgauge_rocq.core.models import AgentConfig


CLAUDE_PERMISSION_MODES = {
    "acceptEdits",
    "auto",
    "bypassPermissions",
    "default",
    "dontAsk",
    "plan",
}


class ClaudeCodeAgent:
    def __init__(self, config: AgentConfig):
        if config.type not in {"claude", "claude_code"}:
            raise ValueError(f"Unsupported agent type for ClaudeCodeAgent: {config.type}")
        self._config = config

    def run(
        self,
        *,
        prompt: str,
        workdir: Path,
        stream_path: Path,
        last_message_path: Path,
    ) -> AgentRunResult:
        workdir = workdir.resolve()
        stream_path = stream_path.resolve()
        last_message_path = last_message_path.resolve()
        stderr_path = stream_path.with_suffix(".stderr.txt")
        stream_path.parent.mkdir(parents=True, exist_ok=True)
        last_message_path.parent.mkdir(parents=True, exist_ok=True)
        command = self._command(prompt)
        execution = run_agent_command(
            command, workdir=workdir, stdout=stream_path, stderr=stderr_path,
            last_message=last_message_path, timeout=self._config.timeout_seconds,
        )
        payload = _parse_claude_json(stream_path)
        _write_last_message(last_message_path, payload, stream_path)
        return AgentRunResult(
            command=command,
            exit_code=execution.exit_code,
            elapsed_seconds=execution.elapsed_seconds,
            attempts=execution.attempts,
            stdout_path=str(stream_path),
            stderr_path=str(stderr_path),
            last_message_path=str(last_message_path),
            tokens_used=_tokens_used(payload),
        )

    def _command(self, prompt: str) -> list[str]:
        command = [
            "claude",
            "-p",
            "--permission-mode",
            self._permission_mode(),
            "--output-format",
            "json",
            "--no-session-persistence",
        ]
        if self._config.model:
            command.extend(["--model", self._config.model])
        command.append(prompt)
        return command

    def _permission_mode(self) -> str:
        if self._config.approval in CLAUDE_PERMISSION_MODES:
            return self._config.approval
        return "acceptEdits"


def _parse_claude_json(path: Path) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    text = path.read_text(errors="ignore").strip()
    if not text:
        return None
    try:
        payload = json.loads(text)
    except json.JSONDecodeError:
        return None
    return payload if isinstance(payload, dict) else None


def _write_last_message(
    last_message_path: Path,
    payload: dict[str, Any] | None,
    stream_path: Path,
) -> None:
    if payload and isinstance(payload.get("result"), str):
        last_message_path.write_text(str(payload["result"]))
        return
    if stream_path.is_file():
        last_message_path.write_text(stream_path.read_text(errors="ignore"))


def _tokens_used(payload: dict[str, Any] | None) -> int | None:
    if not payload:
        return None
    usage = payload.get("usage")
    if not isinstance(usage, dict):
        return None
    total = 0
    found = False
    for key in (
        "input_tokens",
        "cache_creation_input_tokens",
        "cache_read_input_tokens",
        "output_tokens",
    ):
        value = usage.get(key)
        if isinstance(value, int):
            total += value
            found = True
    return total if found else None
