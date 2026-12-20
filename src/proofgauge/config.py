from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml


@dataclass(frozen=True)
class AgentSpec:
    type: str = "codex-cli"
    model: str | None = "gpt-6.1-terra"
    label: str = "codex-gpt61terra"
    reasoning_effort: str | None = "high"


@dataclass(frozen=True)
class StageSpec:
    id: str
    ecosystem: str
    command: str
    enabled: bool = True
    options: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class ProofGaugeConfig:
    name: str
    output_dir: Path
    agent: AgentSpec = field(default_factory=AgentSpec)
    stages: list[StageSpec] = field(default_factory=list)
    dry_run: bool = False


def load_config(path: Path) -> ProofGaugeConfig:
    data = yaml.safe_load(path.read_text(encoding="utf-8")) or {}
    base_dir = path.parent
    agent_data = data.get("agent", {}) or {}
    agent_type = str(agent_data.get("type", "codex-cli"))
    agent_model = agent_data["model"] if "model" in agent_data else _default_agent_model(agent_type)
    agent = AgentSpec(
        type=agent_type,
        reasoning_effort=(
            agent_data.get("reasoning_effort", "high")
            if agent_type.replace("_", "-") in {"codex", "codex-cli"} else None
        ),
        model=agent_model,
        label=str(agent_data.get("label") or _default_agent_label(agent_type, agent_model)),
    )
    if agent.reasoning_effort not in {None, "low", "medium", "high", "xhigh", "max", "ultra"}:
        raise ValueError("Invalid Codex reasoning_effort")
    stages = [
        StageSpec(
            id=str(item["id"]),
            ecosystem=str(item["ecosystem"]),
            command=str(item["command"]),
            enabled=bool(item.get("enabled", True)),
            options=dict(item.get("options", {}) or {}),
        )
        for item in data.get("stages", [])
    ]
    output_dir = Path(data.get("output_dir", "runs/default"))
    if not output_dir.is_absolute():
        output_dir = (base_dir / output_dir).resolve()
    return ProofGaugeConfig(
        name=str(data.get("name", path.stem)),
        output_dir=output_dir,
        agent=agent,
        stages=stages,
        dry_run=bool(data.get("dry_run", False)),
    )


def _default_agent_model(agent_type: str) -> str | None:
    if agent_type.replace("_", "-") in {"claude", "claude-code"}:
        return "claude-sonnet-4-6"
    if agent_type.replace("_", "-") in {"opencode", "open-code"}:
        return "openrouter/deepseek/deepseek-v4-flash"
    return "gpt-6.1-terra"


def _default_agent_label(agent_type: str, model: str | None) -> str:
    if agent_type.replace("_", "-") in {"claude", "claude-code"}:
        return model or "claude-sonnet-4-6"
    if agent_type.replace("_", "-") in {"opencode", "open-code"}:
        return "opencode-deepseek-v4-flash"
    if model == "gpt-6.1-terra":
        return "codex-gpt61terra"
    return str(model or agent_type).replace(".", "").replace("_", "-")
