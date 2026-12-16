from __future__ import annotations

from proofgauge_rocq.agents.agy_cli import AgyCliAgent
from proofgauge_rocq.agents.base import ExternalAgent
from proofgauge_rocq.agents.claude_code import ClaudeCodeAgent
from proofgauge_rocq.agents.codex_cli import CodexCliAgent
from proofgauge_rocq.agents.opencode import OpenCodeAgent
from proofgauge_rocq.core.models import AgentConfig


def create_agent(config: AgentConfig) -> ExternalAgent:
    if config.type in {"codex", "codex_cli", "codex-cli"}:
        return CodexCliAgent(config)
    if config.type in {"agy", "agy_cli", "agy-cli"}:
        return AgyCliAgent(config)
    if config.type in {"claude", "claude_code"}:
        return ClaudeCodeAgent(config)
    if config.type in {"opencode", "open_code"}:
        return OpenCodeAgent(config)
    raise ValueError(f"Unsupported agent type: {config.type}")
