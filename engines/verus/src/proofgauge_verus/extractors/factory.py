from __future__ import annotations

from proofgauge_verus.analysis.verus_runner import VerusRunner
from proofgauge_verus.core.enums import ExperimentType
from proofgauge_verus.core.exceptions import ConfigError
from proofgauge_verus.core.protocols import ResultExtractor


class ExtractorFactory:
    @staticmethod
    def create(
        experiment_type: ExperimentType | str,
        verus_runner: VerusRunner | None = None,
    ) -> ResultExtractor:
        if isinstance(experiment_type, str):
            try:
                experiment_type = ExperimentType(experiment_type)
            except ValueError:
                raise ConfigError(f"Unknown experiment type: {experiment_type}")

        if experiment_type == ExperimentType.VERIFICATION:
            from proofgauge_verus.extractors.verification import VerificationExtractor

            return VerificationExtractor(verus_runner=verus_runner)
        elif experiment_type == ExperimentType.PROOF_MAINTENANCE:
            from proofgauge_verus.extractors.proof_maintenance import (
                ProofMaintenanceExtractor,
            )

            return ProofMaintenanceExtractor(verus_runner=verus_runner)
        else:
            raise ConfigError(f"No extractor for experiment type: {experiment_type}")
