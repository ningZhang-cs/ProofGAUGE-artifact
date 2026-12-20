from enum import Enum

try:
    from enum import StrEnum
except ImportError:
    class StrEnum(str, Enum):
        pass


class ExperimentType(StrEnum):
    VERIFICATION = "verification"
    PROOF_MAINTENANCE = "proof_maintenance"


class SkillsConfig(StrEnum):
    NONE = "none"
    FULL = "full"
    DOCS_ONLY = "docs_only"
    TOOLS_ONLY = "tools_only"
    PROOF_MAINTENANCE = "proof_maintenance"
    VER_SUCCESS_FIRST = "ver_success_first"
    VER_EFFICIENCY_FIRST = "ver_efficiency_first"
    MAINTAINABLE_PROVE = "maintainable_prove"

    @property
    def is_maintainable_prove(self) -> bool:
        return self == SkillsConfig.MAINTAINABLE_PROVE

    @property
    def is_proof_maintenance(self) -> bool:
        return self == SkillsConfig.PROOF_MAINTENANCE

    @property
    def experiment_type(self) -> ExperimentType:
        if self.is_proof_maintenance:
            return ExperimentType.PROOF_MAINTENANCE
        return ExperimentType.VERIFICATION


class AgentType(StrEnum):
    CODEX_CLI = "codex-cli"
    CLAUDE_CODE = "claude-code"
    OPENCODE = "opencode"
    AGY_CLI = "agy-cli"
