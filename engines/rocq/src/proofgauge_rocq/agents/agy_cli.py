from __future__ import annotations

from pathlib import Path

from proofgauge.agent_retry import run_agent_command
from proofgauge.agy_runner import build_agy_print_command, parse_agy_output
from proofgauge_rocq.agents.base import AgentRunResult
from proofgauge_rocq.core.models import AgentConfig


class AgyCliAgent:
    def __init__(self, config: AgentConfig):
        if config.type not in {"agy", "agy_cli", "agy-cli"}:
            raise ValueError(f"Unsupported agent type for AgyCliAgent: {config.type}")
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
        command = build_agy_print_command(
            prompt=prompt,
            model=self._config.model,
            reasoning_effort=self._config.reasoning_effort,
            timeout_seconds=self._config.timeout_seconds,
            output_format="json",
        )
        execution = run_agent_command(
            command,
            workdir=workdir,
            stdout=stream_path,
            stderr=stderr_path,
            last_message=last_message_path,
            timeout=self._config.timeout_seconds,
        )
        metrics = parse_agy_output(
            stream_path,
            stderr_path=stderr_path,
            last_message_path=last_message_path,
            model=str(self._config.model or ""),
            reasoning_effort=str(self._config.reasoning_effort or ""),
        )
        return AgentRunResult(
            command=command,
            exit_code=execution.exit_code,
            elapsed_seconds=execution.elapsed_seconds,
            attempts=execution.attempts,
            stdout_path=str(stream_path),
            stderr_path=str(stderr_path),
            last_message_path=str(last_message_path),
            tokens_used=metrics.total_tokens if metrics.token_source else None,
            total_input_tokens=metrics.total_input_tokens if metrics.token_source else None,
            cached_input_tokens=metrics.cached_input_tokens if metrics.token_source else None,
            total_output_tokens=metrics.total_output_tokens if metrics.token_source else None,
            reasoning_output_tokens=metrics.reasoning_output_tokens if metrics.token_source else None,
            non_cached_tokens=metrics.non_cached_tokens if metrics.token_source else None,
            total_turns=metrics.total_turns if metrics.total_turns else None,
            tool_calls=metrics.tool_calls,
            model=metrics.model or self._config.model,
            reasoning_effort=metrics.reasoning_effort or self._config.reasoning_effort,
            codex_cli_version=metrics.codex_cli_version or None,
            session_id=metrics.session_id or None,
            token_source=metrics.token_source or None,
        )
