from __future__ import annotations

import inspect
from typing import Any

from proofgauge_verus.core.enums import AgentType
from proofgauge_verus.core.exceptions import ConfigError
from proofgauge_verus.core.protocols import CLIAgent


class AgentFactory:
    _registry: dict[AgentType, type[CLIAgent]] = {}

    @classmethod
    def register(cls, agent_type: AgentType, agent_class: type[CLIAgent]) -> None:
        cls._registry[agent_type] = agent_class

    @classmethod
    def create(cls, agent_type: AgentType | str, **kwargs: Any) -> CLIAgent:
        if isinstance(agent_type, str):
            try:
                agent_type = AgentType(agent_type)
            except ValueError as err:
                raise ConfigError(f"Unknown agent type: {agent_type}") from err

        if agent_type not in cls._registry:
            cls._register_builtins()

        if agent_type not in cls._registry:
            raise ConfigError(
                f"Agent type '{agent_type.value}' not registered. "
                f"Available: {[t.value for t in cls._registry]}"
            )

        agent_cls = cls._registry[agent_type]

        sig = inspect.signature(agent_cls.__init__)
        params = sig.parameters
        has_var_keyword = any(
            p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values()
        )
        if not has_var_keyword:
            accepted = {
                name
                for name, p in params.items()
                if name != "self"
                and p.kind
                in (inspect.Parameter.POSITIONAL_OR_KEYWORD, inspect.Parameter.KEYWORD_ONLY)
            }
            kwargs = {k: v for k, v in kwargs.items() if k in accepted}

        return agent_cls(**kwargs)

    @classmethod
    def _register_builtins(cls) -> None:
        from proofgauge_verus.agents.agy_cli import AgyCliAgent
        from proofgauge_verus.agents.claude import ClaudeAgent
        from proofgauge_verus.agents.codex_cli import CodexCliAgent
        from proofgauge_verus.agents.opencode import OpenCodeAgent

        if AgentType.CODEX_CLI not in cls._registry:
            cls._registry[AgentType.CODEX_CLI] = CodexCliAgent
        if AgentType.CLAUDE_CODE not in cls._registry:
            cls._registry[AgentType.CLAUDE_CODE] = ClaudeAgent
        if AgentType.OPENCODE not in cls._registry:
            cls._registry[AgentType.OPENCODE] = OpenCodeAgent
        if AgentType.AGY_CLI not in cls._registry:
            cls._registry[AgentType.AGY_CLI] = AgyCliAgent

    @classmethod
    def available_types(cls) -> list[str]:
        cls._register_builtins()
        return [t.value for t in cls._registry]
