class VerusEngineError(Exception):
    pass


class ConfigError(VerusEngineError):
    pass


class VerusNotFoundError(VerusEngineError):
    pass


class WorkspaceError(VerusEngineError):
    pass
