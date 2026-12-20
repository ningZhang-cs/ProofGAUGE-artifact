from __future__ import annotations

import socket
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from pydantic import BaseModel, Field, field_validator

from proofgauge_verus.core.enums import AgentType, ExperimentType, SkillsConfig


class AgentConfig(BaseModel):
    type: AgentType = AgentType.CODEX_CLI
    model: str | None = "gpt-5.5"
    reasoning_effort: str | None = "high"

    class Config:
        use_enum_values = True


class VerusConfig(BaseModel):
    path: str | None = None
    timeout_seconds: int = 90


class ExperimentConfig(BaseModel):
    name: str
    skills_config: SkillsConfig = SkillsConfig.NONE
    tasks_dir: str = "benchmarks/verusage-maintainability-sampled-100"
    agent: AgentConfig = Field(default_factory=AgentConfig)
    verus: VerusConfig = Field(default_factory=VerusConfig)
    parallel: int = 5
    task_timeout_seconds: int = 300
    max_retries: int = 1
    force: bool = False
    custom_prompt: str | None = None
    output_model_label: str | None = None

    class Config:
        use_enum_values = True

    @property
    def experiment_type(self) -> ExperimentType:
        sc = (
            SkillsConfig(self.skills_config)
            if isinstance(self.skills_config, str)
            else self.skills_config
        )
        return sc.experiment_type

    @property
    def is_proof_maintenance(self) -> bool:
        sc = (
            SkillsConfig(self.skills_config)
            if isinstance(self.skills_config, str)
            else self.skills_config
        )
        return getattr(sc, "is_proof_maintenance", False)

    @property
    def output_dir_name(self) -> str:
        label = self.output_model_label or self.agent.model or "default"
        model_short = label.split("/")[-1]
        return f"{self.name}--{model_short}"

    @field_validator("parallel")
    @classmethod
    def validate_parallel(cls, v: int) -> int:
        if v < 1:
            raise ValueError("parallel must be >= 1")
        return v

    @field_validator("task_timeout_seconds")
    @classmethod
    def validate_timeout(cls, v: int) -> int:
        if v < 10:
            raise ValueError("task_timeout_seconds must be >= 10")
        return v

    @classmethod
    def from_yaml(cls, yaml_path: str | Path) -> ExperimentConfig:
        import yaml

        from proofgauge_verus.core.exceptions import ConfigError

        path = Path(yaml_path)
        if not path.exists():
            raise ConfigError(f"Config file not found: {path}")

        try:
            with open(path, encoding="utf-8") as f:
                data = yaml.safe_load(f)
        except yaml.YAMLError as e:
            raise ConfigError(f"Invalid YAML in {path}: {e}") from e

        if not isinstance(data, dict):
            raise ConfigError(f"Config file must contain a YAML mapping, got {type(data)}")

        return cls(**data)

    def to_yaml(self, yaml_path: str | Path) -> None:
        import yaml

        path = Path(yaml_path)
        path.parent.mkdir(parents=True, exist_ok=True)

        data = self.model_dump()
        with open(path, "w", encoding="utf-8") as f:
            yaml.dump(data, f, default_flow_style=False, sort_keys=False)

    def to_config_json(self) -> dict[str, Any]:
        return {
            "experiment": self.name,
            "skills_config": self.skills_config,
            "tasks_dir": self.tasks_dir,
            "verus_path": self.verus.path or "auto-detect",
            "model": self.agent.model or "default",
            "model_label": self.output_model_label or self.agent.model or "default",
            "model_short": (
                self.output_model_label or self.agent.model or "default"
            ).split("/")[-1],
            "parallel": self.parallel,
            "task_timeout": self.task_timeout_seconds,
            "cli_tool": self.agent.type,
            "start_time": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "hostname": socket.gethostname(),
        }
