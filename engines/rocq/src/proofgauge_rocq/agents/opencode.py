from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any

from proofgauge.agent_retry import run_agent_command
from proofgauge_rocq.agents.base import AgentRunResult
from proofgauge_rocq.core.models import AgentConfig


class OpenCodeAgent:
    def __init__(self, config: AgentConfig):
        if config.type not in {"opencode", "open_code"}:
            raise ValueError(f"Unsupported agent type for OpenCodeAgent: {config.type}")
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
        command = self._command(prompt, workdir)
        execution = run_agent_command(
            command, workdir=workdir, stdout=stream_path, stderr=stderr_path,
            last_message=last_message_path, timeout=self._config.timeout_seconds,
            env=_subprocess_env(),
        )
        _write_last_message(last_message_path, stream_path)
        return AgentRunResult(
            command=command,
            exit_code=execution.exit_code,
            elapsed_seconds=execution.elapsed_seconds,
            attempts=execution.attempts,
            stdout_path=str(stream_path),
            stderr_path=str(stderr_path),
            last_message_path=str(last_message_path),
            tokens_used=_tokens_used(stream_path),
        )

    def _command(self, prompt: str, workdir: Path) -> list[str]:
        command = [
            "opencode",
            "--pure",
            "run",
            "--format",
            "json",
            "--dir",
            str(workdir),
            "--dangerously-skip-permissions",
        ]
        if self._config.model:
            command.extend(["--model", self._config.model])
        command.append(prompt)
        return command


def _write_last_message(last_message_path: Path, stream_path: Path) -> None:
    if not stream_path.is_file():
        last_message_path.write_text("")
        return
    text_parts: list[str] = []
    for entry in _json_entries(stream_path):
        text = _entry_text(entry)
        if text:
            text_parts.append(text)
    last_text = "".join(text_parts)
    if not last_text:
        last_text = stream_path.read_text(errors="ignore")
    last_message_path.write_text(last_text)


def _tokens_used(stream_path: Path) -> int | None:
    total_tokens = 0
    found = False
    for entry in _json_entries(stream_path):
        usage = entry.get("usage")
        if isinstance(usage, dict):
            entry_total = _int_value(usage.get("total_tokens") or usage.get("total"))
            if entry_total:
                total_tokens += entry_total
            else:
                total_tokens += _int_value(usage.get("input_tokens") or usage.get("input"))
                total_tokens += _int_value(usage.get("output_tokens") or usage.get("output"))
            found = True
        part = entry.get("part")
        if isinstance(part, dict):
            tokens = part.get("tokens")
            if isinstance(tokens, dict):
                entry_total = _int_value(tokens.get("total"))
                if entry_total:
                    total_tokens += entry_total
                else:
                    total_tokens += _int_value(tokens.get("input"))
                    total_tokens += _int_value(tokens.get("output"))
                found = True
    return total_tokens if found else None


def _json_entries(stream_path: Path) -> list[dict[str, Any]]:
    if not stream_path.is_file():
        return []
    entries: list[dict[str, Any]] = []
    for line in stream_path.read_text(errors="ignore").splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            entry = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(entry, dict):
            entries.append(entry)
    return entries


def _entry_text(entry: dict[str, Any]) -> str:
    text = entry.get("text")
    if isinstance(text, str):
        return text
    part = entry.get("part")
    if isinstance(part, dict):
        part_text = part.get("text")
        if isinstance(part_text, str):
            return part_text
    message = entry.get("message")
    if isinstance(message, str):
        return message
    return ""


def _int_value(value: Any) -> int:
    return value if isinstance(value, int) else 0


def _subprocess_env() -> dict[str, str]:
    env = os.environ.copy()
    env["OPENCODE_CONFIG_CONTENT"] = json.dumps(_opencode_config())
    env["OPENCODE_DISABLE_CLAUDE_CODE"] = "true"
    env["OPENCODE_DISABLE_CLAUDE_CODE_PROMPT"] = "true"
    env["OPENCODE_DISABLE_CLAUDE_CODE_SKILLS"] = "true"
    env["OPENCODE_DISABLE_DEFAULT_PLUGINS"] = "true"
    return env


def _opencode_config() -> dict[str, Any]:
    return {
        "$schema": "https://opencode.ai/config.json",
        "permission": {
            "*": "allow",
            "external_directory": {"*": "deny"},
            "task": "deny",
            "webfetch": "deny",
            "websearch": "deny",
        },
    }
