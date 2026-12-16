from __future__ import annotations

from typing import Protocol

from proofgauge_rocq.core.models import MaintenanceEventSpec
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor


class EventApplier(Protocol):
    def apply(self, content: str, event: MaintenanceEventSpec) -> str:
        pass


class ReplaceTheoremStatementApplier:
    def __init__(self, extractor: TheoremBlockExtractor | None = None):
        self._extractor = extractor or TheoremBlockExtractor()

    def apply(self, content: str, event: MaintenanceEventSpec) -> str:
        return self._extractor.replace_statement(
            content,
            theorem_name=event.edit.theorem_name,
            statement=event.edit.statement,
        )


class ReplaceFileEventApplier:
    def __init__(self, extractor: TheoremBlockExtractor | None = None):
        self._extractor = extractor or TheoremBlockExtractor()

    def apply(self, content: str, event: MaintenanceEventSpec) -> str:
        if event.edit.changed_task_path is None:
            raise ValueError(f"replace_file event lacks changed_task_path: {event.event_id}")
        changed_content = event.edit.changed_task_path.read_text()
        old_proof = _proof_from_block(
            self._extractor.find(content, event.edit.theorem_name).text
        )
        return self._extractor.replace(
            changed_content,
            theorem_name=event.edit.theorem_name,
            statement=event.edit.statement,
            proof=old_proof,
        )


class EventApplierFactory:
    def create(self, kind: str) -> EventApplier:
        if kind == "replace_theorem_statement":
            return ReplaceTheoremStatementApplier()
        if kind == "replace_file":
            return ReplaceFileEventApplier()
        raise ValueError(f"Unsupported event edit: {kind}")


def _proof_from_block(block: str) -> str:
    lines = block.splitlines()
    proof_start = 1
    for index, line in enumerate(lines):
        if line.strip().startswith("Proof"):
            proof_start = index
            break
    return "\n".join(lines[proof_start:]).strip()
