from __future__ import annotations

from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Protocol


@dataclass(frozen=True)
class AgentRunResult:
    command: list[str]
    exit_code: int
    elapsed_seconds: float
    stdout_path: str
    stderr_path: str
    last_message_path: str
    tokens_used: int | None = None
    total_input_tokens: int | None = None
    cached_input_tokens: int | None = None
    total_output_tokens: int | None = None
    reasoning_output_tokens: int | None = None
    non_cached_tokens: int | None = None
    total_turns: int | None = None
    tool_calls: int | None = None
    model: str | None = None
    reasoning_effort: str | None = None
    codex_cli_version: str | None = None
    session_id: str | None = None
    token_source: str | None = None
    attempts: list[dict] = field(default_factory=list)

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


class ExternalAgent(Protocol):
    def run(
        self,
        *,
        prompt: str,
        workdir: Path,
        stream_path: Path,
        last_message_path: Path,
    ) -> AgentRunResult:
        pass
