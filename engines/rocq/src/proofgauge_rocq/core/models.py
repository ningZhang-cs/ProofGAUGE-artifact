from __future__ import annotations

from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any


ALLOWED_CHANGE_TYPES = {
    "contract-evolution",
    "exec-behavior-evolution",
    "boundary-case-support",
    "representation-refactoring",
}


@dataclass(frozen=True)
class AgentConfig:
    type: str = "codex"
    profile: str | None = None
    model: str | None = None
    sandbox: str = "workspace-write"
    approval: str = "never"
    timeout_seconds: int = 300
    reasoning_effort: str | None = "high"

    def __post_init__(self) -> None:
        if self.timeout_seconds <= 0:
            raise ValueError("Agent timeout must be positive")
        if self.model is None:
            if self.type in {"claude", "claude_code"}:
                object.__setattr__(self, "model", "claude-sonnet-4-6")
            elif self.type in {"opencode", "open_code"}:
                object.__setattr__(self, "model", "openrouter/deepseek/deepseek-v4-flash")
            elif self.type in {"codex", "codex_cli", "codex-cli"}:
                object.__setattr__(self, "model", "gpt-6.1-terra")
            elif self.type in {"agy", "agy_cli", "agy-cli"}:
                object.__setattr__(self, "model", "gemini-4-hydrogen-high")
        if self.type not in {"codex", "codex_cli", "codex-cli", "agy", "agy_cli", "agy-cli"}:
            object.__setattr__(self, "reasoning_effort", None)
        elif self.reasoning_effort not in {"none", "low", "medium", "high", "xhigh", "max", "ultra"}:
            raise ValueError("Invalid reasoning_effort")

    @staticmethod
    def from_dict(data: dict[str, Any] | None) -> "AgentConfig":
        data = data or {}
        return AgentConfig(
            type=str(data.get("type", "codex")),
            profile=data.get("profile"),
            model=data.get("model"),
            sandbox=str(data.get("sandbox", "workspace-write")),
            approval=str(data.get("approval", "never")),
            timeout_seconds=int(data.get("timeout_seconds", 300)),
            reasoning_effort=data.get("reasoning_effort", "high"),
        )


@dataclass(frozen=True)
class AgentTaskSpec:
    task_id: str
    theorem_name: str
    path: Path
    source: str | None = None
    compile_before: list[Path] | None = None

    @staticmethod
    def from_dict(data: dict[str, Any], *, base_dir: Path) -> "AgentTaskSpec":
        return AgentTaskSpec(
            task_id=str(data["task_id"]),
            theorem_name=str(data["theorem_name"]),
            path=_resolve_path(base_dir, data["path"]),
            source=data.get("source"),
            compile_before=(
                [Path(item) for item in data["compile_before"]]
                if "compile_before" in data
                else None
            ),
        )


@dataclass(frozen=True)
class RocqProjectConfig:
    root: Path
    coqc_args: list[str] = field(default_factory=list)
    compile_before: list[Path] = field(default_factory=list)
    timeout_seconds: int = 60

    @staticmethod
    def from_dict(data: dict[str, Any], *, base_dir: Path) -> "RocqProjectConfig":
        root = _resolve_path(base_dir, data.get("root", "."))
        return RocqProjectConfig(
            root=root,
            coqc_args=[str(arg) for arg in data.get("coqc_args", [])],
            compile_before=[
                Path(item) for item in data.get("compile_before", [])
            ],
            timeout_seconds=int(data.get("timeout_seconds", 60)),
        )


@dataclass(frozen=True)
class VariantSpec:
    task_id: str
    variant_id: str
    path: Path
    theorem_name: str | None = None
    source: str | None = None
    compile_before: list[Path] | None = None

    @staticmethod
    def from_dict(data: dict[str, Any], *, base_dir: Path) -> "VariantSpec":
        return VariantSpec(
            task_id=str(data["task_id"]),
            variant_id=str(data["variant_id"]),
            path=_resolve_path(base_dir, data["path"]),
            theorem_name=data.get("theorem_name"),
            source=data.get("source"),
            compile_before=(
                [Path(item) for item in data["compile_before"]]
                if "compile_before" in data
                else None
            ),
        )


@dataclass(frozen=True)
class EventEditSpec:
    kind: str
    theorem_name: str
    statement: str
    changed_task_path: Path | None = None
    patch_path: Path | None = None

    @staticmethod
    def from_dict(data: dict[str, Any], *, base_dir: Path | None = None) -> "EventEditSpec":
        return EventEditSpec(
            kind=str(data.get("kind", "replace_theorem_statement")),
            theorem_name=str(data["theorem_name"]),
            statement=str(data["statement"]),
            changed_task_path=_resolve_optional_path(base_dir, data.get("changed_task_path")),
            patch_path=_resolve_optional_path(base_dir, data.get("patch_path")),
        )


@dataclass(frozen=True)
class MaintenanceEventSpec:
    event_id: str
    task_id: str
    description: str
    change_type: str
    changed_symbols: list[str]
    edit: EventEditSpec

    @staticmethod
    def from_dict(data: dict[str, Any], *, base_dir: Path | None = None) -> "MaintenanceEventSpec":
        _assert_public_event_has_no_oracle(data)
        change_type = str(data.get("change_type") or data.get("realism_category") or "")
        _assert_known_change_type(change_type)
        return MaintenanceEventSpec(
            event_id=str(data["event_id"]),
            task_id=str(data["task_id"]),
            description=str(data.get("description", "")),
            change_type=change_type,
            changed_symbols=[str(item) for item in data.get("changed_symbols", [])],
            edit=EventEditSpec.from_dict(data["edit"], base_dir=base_dir),
        )


@dataclass(frozen=True)
class PipelineConfig:
    dataset_id: str
    project: RocqProjectConfig
    variants: list[VariantSpec]
    events: list[MaintenanceEventSpec] = field(default_factory=list)
    repair_strategy: str = "generic_tactic_search"
    agent: AgentConfig = field(default_factory=AgentConfig)
    agent_tasks: list[AgentTaskSpec] = field(default_factory=list)

    @staticmethod
    def from_dict(data: dict[str, Any], *, base_dir: Path) -> "PipelineConfig":
        return PipelineConfig(
            dataset_id=str(data["dataset_id"]),
            project=RocqProjectConfig.from_dict(
                data.get("project", {}),
                base_dir=base_dir,
            ),
            variants=[
                VariantSpec.from_dict(item, base_dir=base_dir)
                for item in data.get("variants", [])
            ],
            events=[
                MaintenanceEventSpec.from_dict(item, base_dir=base_dir)
                for item in data.get("events", [])
            ],
            repair_strategy=str(data.get("repair_strategy", "generic_tactic_search")),
            agent=AgentConfig.from_dict(data.get("agent")),
            agent_tasks=[
                AgentTaskSpec.from_dict(item, base_dir=base_dir)
                for item in data.get("agent_tasks", [])
            ],
        )


@dataclass(frozen=True)
class VerificationRecord:
    target: str
    success: bool | None
    elapsed_seconds: float | None
    command: list[str]
    stderr: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class VariantResult:
    task_id: str
    variant_id: str
    theorem_name: str | None
    path: str
    source: str | None
    verifier: VerificationRecord
    metrics: dict[str, int | float]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class RepairResult:
    task_id: str
    event_id: str
    variant_id: str
    trial_dir: str
    changed_path: str
    repaired_path: str
    pre_repair: VerificationRecord
    post_repair: VerificationRecord
    repair_metrics: dict[str, int | float | bool | None]
    final_metrics: dict[str, int | float]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _resolve_path(base_dir: Path, value: str | Path) -> Path:
    path = Path(value)
    return path if path.is_absolute() else (base_dir / path).resolve()


def _resolve_optional_path(base_dir: Path | None, value: Any) -> Path | None:
    if not value:
        return None
    path = Path(str(value))
    if path.is_absolute():
        return path
    return _resolve_path(base_dir, path) if base_dir is not None else path


def _assert_public_event_has_no_oracle(data: dict[str, Any]) -> None:
    denied = {"repair", "proof", "oracle", "solution", "answer", "final"}
    leaked = _oracle_like_keys(data, denied=denied)
    if leaked:
        raise ValueError(
            "Public event contains oracle-like fields: "
            + ", ".join(leaked)
            + ". Put feasibility proofs in a hidden audit file instead."
        )


def _assert_known_change_type(change_type: str) -> None:
    if change_type not in ALLOWED_CHANGE_TYPES:
        raise ValueError(
            f"Unknown change_type `{change_type}`. Expected one of: "
            + ", ".join(sorted(ALLOWED_CHANGE_TYPES))
        )


def _oracle_like_keys(value: Any, *, denied: set[str], prefix: str = "") -> list[str]:
    leaked: list[str] = []
    if isinstance(value, dict):
        for key, nested in value.items():
            path = f"{prefix}.{key}" if prefix else str(key)
            if str(key).lower() in denied:
                leaked.append(path)
            leaked.extend(_oracle_like_keys(nested, denied=denied, prefix=path))
    elif isinstance(value, list):
        for index, nested in enumerate(value):
            leaked.extend(_oracle_like_keys(nested, denied=denied, prefix=f"{prefix}[{index}]"))
    return sorted(leaked)
