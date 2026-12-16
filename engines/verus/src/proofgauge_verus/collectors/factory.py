from __future__ import annotations

from proofgauge_verus.core.enums import ExperimentType
from proofgauge_verus.core.exceptions import ConfigError
from proofgauge_verus.core.protocols import ResultCollector


class CollectorFactory:
    @staticmethod
    def create(experiment_type: ExperimentType | str) -> ResultCollector:
        if isinstance(experiment_type, str):
            try:
                experiment_type = ExperimentType(experiment_type)
            except ValueError:
                raise ConfigError(f"Unknown experiment type: {experiment_type}")

        if experiment_type == ExperimentType.VERIFICATION:
            from proofgauge_verus.collectors.verification import VerificationCollector

            return VerificationCollector()
        elif experiment_type == ExperimentType.PROOF_MAINTENANCE:
            from proofgauge_verus.collectors.proof_maintenance import ProofMaintenanceCollector

            return ProofMaintenanceCollector()
        else:
            raise ConfigError(f"No collector for experiment type: {experiment_type}")
