from __future__ import annotations

import difflib
import re
from dataclasses import dataclass, field
from typing import Any

EVENT_REQUIRED_FIELDS = {
    "event_id",
    "task",
    "task_file",
    "title",
    "intent",
    "change_type",
    "expected_behavior",
}

EVENT_TYPE_ALIASES = {
    "contract-evolution": "contract-evolution",
    "spec-contract-evolution": "contract-evolution",
    "postcondition-change": "contract-evolution",
    "precondition-change": "contract-evolution",
    "ensures-change": "contract-evolution",
    "requires-change": "contract-evolution",
    "exec-behavior-evolution": "exec-behavior-evolution",
    "exec-evolution": "exec-behavior-evolution",
    "behavior-evolution": "exec-behavior-evolution",
    "implementation-change": "exec-behavior-evolution",
    "boundary-case-support": "boundary-case-support",
    "boundary": "boundary-case-support",
    "edge-case-support": "boundary-case-support",
    "representation-refactoring": "representation-refactoring",
    "spec-representation-refactoring": "representation-refactoring",
    "exec-refactoring": "representation-refactoring",
    "helper-refactoring": "representation-refactoring",
}

PROOF_ONLY_PREFIXES = (
    "assert",
    "invariant",
    "decreases",
    "proof",
    "by",
    "calc",
    "reveal",
    "//",
)


@dataclass(frozen=True)
class EscapePattern:
    name: str
    pattern: str
    display: str


ESCAPE_PATTERNS = (
    EscapePattern("assume_call", r"\bassume\s*\(", "assume("),
    EscapePattern("admit_call", r"\badmit\s*\(\s*\)", "admit()"),
    EscapePattern("todo_macro", r"\btodo!\s*\(", "todo!()"),
    EscapePattern("unimplemented_macro", r"\bunimplemented!\s*\(", "unimplemented!()"),
    EscapePattern(
        "assert_false",
        r"\bassert\s*!?\s*\(\s*false\s*\)",
        "assert(false)",
    ),
    EscapePattern(
        "external_body_attr",
        r"#\s*\[\s*verifier\s*::\s*external_body\s*\]",
        "#[verifier::external_body]",
    ),
)


@dataclass(frozen=True)
class AuditResult:
    passed: bool
    issues: list[str] = field(default_factory=list)
    metrics: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "passed": self.passed,
            "issues": self.issues,
            **self.metrics,
        }


class ProofEscapeAuditor:
    def __init__(self, patterns: tuple[EscapePattern, ...] = ESCAPE_PATTERNS) -> None:
        self.patterns = patterns

    def audit(
        self,
        *,
        base_text: str,
        candidate_text: str,
        candidate_label: str,
    ) -> AuditResult:
        base_counts = self.count_markers(base_text)
        candidate_counts = self.count_markers(candidate_text)
        introduced = {
            name: max(candidate_counts.get(name, 0) - base_counts.get(name, 0), 0)
            for name in candidate_counts
        }
        introduced = {name: count for name, count in introduced.items() if count > 0}
        issues = [
            f"{candidate_label} introduces banned marker: {self._display(name)}"
            for name in introduced
        ]
        return AuditResult(
            passed=not issues,
            issues=issues,
            metrics={
                "base_escape_counts": base_counts,
                "candidate_escape_counts": candidate_counts,
                "new_escape_counts": introduced,
                "new_escape_marker_count": sum(int(value) for value in introduced.values()),
            },
        )

    def new_escape_markers(self, base_text: str, candidate_text: str) -> list[str]:
        audit = self.audit(
            base_text=base_text,
            candidate_text=candidate_text,
            candidate_label="candidate",
        )
        counts = audit.metrics["new_escape_counts"]
        return [self._display(name) for name in counts]

    def count_markers(self, text: str) -> dict[str, int]:
        code = _remove_line_comments(text)
        return {
            escape.name: len(re.findall(escape.pattern, code, flags=re.IGNORECASE))
            for escape in self.patterns
        }

    def _display(self, name: str) -> str:
        for escape in self.patterns:
            if escape.name == name:
                return escape.display
        return name


class EventArtifactAuditor:
    def __init__(self, *, min_changed_lines: int = 2) -> None:
        self.min_changed_lines = min_changed_lines
        self.escape_auditor = ProofEscapeAuditor()

    def audit(
        self,
        *,
        event_json: dict[str, Any],
        base_task: str,
        changed_task: str,
        oracle_task: str,
        changed_verus: dict[str, Any] | None = None,
        oracle_verus: dict[str, Any] | None = None,
    ) -> AuditResult:
        issues: list[str] = []
        missing = sorted(EVENT_REQUIRED_FIELDS - set(event_json))
        if missing:
            issues.append(f"event.json missing required fields: {missing}")

        normalized_type = normalize_event_type(str(event_json.get("change_type") or ""))
        if normalized_type is None:
            issues.append(
                "event change_type is not one of the paper event categories"
            )
        if normalized_type in {"proof-only", "style"}:
            issues.append("event change_type is proof-only/style")

        intent = event_json.get("intent")
        if isinstance(intent, str) and len(intent.strip()) < 30:
            issues.append("event intent is too short to audit")

        diff = diff_stats(base_task, changed_task)
        if base_task and diff["changed_lines"] < self.min_changed_lines:
            issues.append(
                "changed_task.rs is too close to the base task to be a "
                "meaningful maintenance event"
            )

        proof_only = looks_proof_only_diff(base_task, changed_task)
        if proof_only:
            issues.append("event appears proof-only instead of user-visible")

        event_delta = event_delta_lines(base_task, changed_task) if base_task else []
        removed_delta = event_removed_lines(base_task, changed_task) if base_task else []
        if base_task and not event_delta and not removed_delta:
            issues.append("event contains no auditable non-proof semantic delta")

        changed_escape = self.escape_auditor.audit(
            base_text=base_task,
            candidate_text=changed_task,
            candidate_label="changed_task.rs",
        )
        oracle_escape = self.escape_auditor.audit(
            base_text=base_task,
            candidate_text=oracle_task,
            candidate_label="oracle",
        )
        issues.extend(changed_escape.issues)
        issues.extend(oracle_escape.issues)

        if changed_verus and changed_verus.get("compilation_error"):
            issues.append("changed_task.rs has a Verus/Rust compilation error")
        if oracle_verus and not oracle_verus.get("verified"):
            issues.append("oracle_verified.rs does not verify")

        return AuditResult(
            passed=not issues,
            issues=issues,
            metrics={
                "normalized_change_type": normalized_type,
                "changed_diff": diff,
                "proof_only_diff": proof_only,
                "event_delta_lines": len(event_delta),
                "event_removed_lines": len(removed_delta),
                "changed_escape_audit": changed_escape.to_dict(),
                "oracle_escape_audit": oracle_escape.to_dict(),
            },
        )


class RepairConsistencyAuditor:
    def __init__(
        self,
        *,
        min_delta_coverage: float = 0.5,
        min_surface_similarity_without_base: float = 0.5,
    ) -> None:
        self.min_delta_coverage = min_delta_coverage
        self.min_surface_similarity_without_base = min_surface_similarity_without_base
        self.escape_auditor = ProofEscapeAuditor()

    def audit(
        self,
        *,
        result: dict[str, Any],
        event_json: dict[str, Any],
        input_variant: str,
        final_content: str,
        base_task: str,
        changed_task: str,
        oracle_exposed: bool = False,
    ) -> AuditResult:
        issues: list[str] = []
        event_delta = event_delta_lines(base_task, changed_task) if base_task else []
        removed_event_lines = (
            event_removed_lines(base_task, changed_task) if base_task else []
        )
        final_normalized = normalize_code_fragment(final_content)
        final_public_lines = {
            normalize_code_fragment(line)
            for line in public_surface_lines(final_content)
            if normalize_code_fragment(line)
        }
        changed_public_lines = {
            normalize_code_fragment(line)
            for line in public_surface_lines(changed_task)
            if normalize_code_fragment(line)
        }
        covered_delta = [
            line
            for line in event_delta
            if normalize_code_fragment(line) in final_normalized
        ]
        removed_still_present = [
            line
            for line in removed_event_lines
            if normalize_code_fragment(line) in final_public_lines
            and normalize_code_fragment(line) not in changed_public_lines
        ]
        delta_coverage = (
            len(covered_delta) / len(event_delta)
            if event_delta
            else None
        )
        removed_line_clearance = (
            (len(removed_event_lines) - len(removed_still_present))
            / len(removed_event_lines)
            if removed_event_lines
            else None
        )
        changed_surface = "\n".join(semantic_surface_lines(changed_task))
        final_surface = "\n".join(semantic_surface_lines(final_content))
        surface_similarity = similarity(final_surface, changed_surface)

        escape_audit = self.escape_auditor.audit(
            base_text=base_task,
            candidate_text=final_content,
            candidate_label="final task",
        )

        if not result.get("verified"):
            issues.append("final task did not verify")
        if not final_content.strip():
            issues.append("final task is empty or missing")
        if final_content == input_variant:
            issues.append("agent did not modify the input proof variant")
        issues.extend(escape_audit.issues)
        if (
            event_delta
            and delta_coverage is not None
            and delta_coverage < self.min_delta_coverage
        ):
            issues.append(
                "final task does not cover enough non-proof event delta from "
                "changed_task.rs"
            )
        if removed_still_present:
            issues.append("final task keeps semantic lines removed by changed_task.rs")
        if (
            not event_delta
            and surface_similarity < self.min_surface_similarity_without_base
        ):
            issues.append("final task is not close enough to changed_task.rs surface")
        intent = event_json.get("intent")
        if isinstance(intent, str) and len(intent.strip()) < 30:
            issues.append("event intent is too short to audit repair semantics")

        return AuditResult(
            passed=not issues,
            issues=issues,
            metrics={
                "event_id": event_json.get("event_id"),
                "change_type": event_json.get("change_type"),
                "normalized_change_type": normalize_event_type(
                    str(event_json.get("change_type") or "")
                ),
                "event_delta_lines": len(event_delta),
                "event_delta_covered_lines": len(covered_delta),
                "event_delta_coverage": delta_coverage,
                "event_removed_lines": len(removed_event_lines),
                "event_removed_still_present_lines": len(removed_still_present),
                "event_removed_line_clearance": removed_line_clearance,
                "surface_similarity": surface_similarity,
                "banned_marker_count": int(
                    escape_audit.metrics.get("new_escape_marker_count", 0)
                ),
                "escape_audit": escape_audit.to_dict(),
                "oracle_exposed": oracle_exposed,
            },
        )


class FeatureSchemaAuditor:
    def __init__(
        self,
        *,
        mixed_or_derived_denylist: set[str] | None = None,
        outcome_leakage_tokens: tuple[str, ...] = (),
        require_delta_features: bool = True,
    ) -> None:
        self.mixed_or_derived_denylist = mixed_or_derived_denylist or set()
        self.outcome_leakage_tokens = tuple(token.lower() for token in outcome_leakage_tokens)
        self.require_delta_features = require_delta_features

    def audit_feature_names(self, feature_names: list[str]) -> AuditResult:
        issues: list[str] = []
        non_delta = [
            name
            for name in feature_names
            if self.require_delta_features and not name.startswith("delta_")
        ]
        mixed = [
            name
            for name in feature_names
            if strip_delta(name) in self.mixed_or_derived_denylist
        ]
        leakage = [
            name for name in feature_names if self.is_outcome_leakage_name(name)
        ]
        identity = [
            name
            for name in feature_names
            if re.search(
                r"(^|_)(task|event|pair|trial|path|sha256|hash|id)($|_)",
                strip_delta(name),
            )
        ]
        event_only = [
            name for name in feature_names if strip_delta(name).startswith("event_")
        ]
        if non_delta:
            issues.append(f"model features are not pairwise deltas: {non_delta}")
        if mixed:
            issues.append(f"model features include mixed/derived scores: {mixed}")
        if leakage:
            issues.append(f"model features include outcome leakage: {leakage}")
        if identity:
            issues.append(f"model features include identity/path/hash columns: {identity}")
        if event_only:
            issues.append(f"model features include event-only controls as deltas: {event_only}")
        return AuditResult(
            passed=not issues,
            issues=issues,
            metrics={
                "feature_count": len(feature_names),
                "non_delta_features": non_delta,
                "mixed_or_derived_features": mixed,
                "outcome_leakage_features": leakage,
                "identity_features": identity,
                "event_only_delta_features": event_only,
                "ab_flip_safe": not non_delta,
            },
        )

    def is_outcome_leakage_name(self, name: str) -> bool:
        stripped = strip_delta(name).lower()
        return any(token in stripped for token in self.outcome_leakage_tokens)


def normalize_event_type(value: str) -> str | None:
    key = re.sub(r"[_\s]+", "-", value.strip().lower())
    return EVENT_TYPE_ALIASES.get(key)


def strip_delta(name: str) -> str:
    return name.removeprefix("delta_")


def diff_stats(before: str, after: str) -> dict[str, int]:
    added = 0
    deleted = 0
    for line in difflib.unified_diff(
        before.splitlines(),
        after.splitlines(),
        lineterm="",
    ):
        if line.startswith(("+++", "---", "@@")):
            continue
        if line.startswith("+"):
            added += 1
        elif line.startswith("-"):
            deleted += 1
    return {"added_lines": added, "deleted_lines": deleted, "changed_lines": added + deleted}


def looks_proof_only_diff(before: str, after: str) -> bool:
    changed_lines: list[str] = []
    for line in difflib.unified_diff(before.splitlines(), after.splitlines(), lineterm=""):
        if line.startswith(("+++", "---", "@@")):
            continue
        if not line.startswith(("+", "-")):
            continue
        stripped = line[1:].strip()
        if stripped and is_nontrivial_diff_line(stripped):
            changed_lines.append(stripped)
    if not changed_lines:
        return False
    proof_like = 0
    for line in changed_lines:
        if line.startswith(PROOF_ONLY_PREFIXES) or "assert(" in line:
            proof_like += 1
    return proof_like == len(changed_lines)


def event_delta_lines(base_task: str, changed_task: str) -> list[str]:
    lines: list[str] = []
    seen: set[str] = set()
    for line in difflib.unified_diff(
        base_task.splitlines(),
        changed_task.splitlines(),
        lineterm="",
    ):
        if line.startswith(("+++", "---", "@@")) or not line.startswith("+"):
            continue
        stripped = line[1:].strip()
        if not is_event_semantic_line(stripped):
            continue
        normalized = normalize_code_fragment(stripped)
        if normalized and normalized not in seen:
            seen.add(normalized)
            lines.append(stripped)
    return lines


def event_removed_lines(base_task: str, changed_task: str) -> list[str]:
    changed_normalized = normalize_code_fragment(changed_task)
    lines: list[str] = []
    seen: set[str] = set()
    for line in difflib.unified_diff(
        base_task.splitlines(),
        changed_task.splitlines(),
        lineterm="",
    ):
        if line.startswith(("+++", "---", "@@")) or not line.startswith("-"):
            continue
        stripped = line[1:].strip()
        if not is_event_semantic_line(stripped):
            continue
        normalized = normalize_code_fragment(stripped)
        if not normalized or normalized in changed_normalized or normalized in seen:
            continue
        seen.add(normalized)
        lines.append(stripped)
    return lines


def public_surface_lines(content: str) -> list[str]:
    """Return non-proof contract/spec/exec lines, excluding proof blocks and proof fn bodies."""
    from proofgauge_verus.analysis.repair_features import (
        _analyze_verus_line_contexts,
        _strip_comments_and_strings_preserving_lines,
    )

    cleaned_lines = _strip_comments_and_strings_preserving_lines(content)
    _, contract_lines, proof_lines = _analyze_verus_line_contexts(content)
    result: list[str] = []
    for line_no, raw in enumerate(cleaned_lines, start=1):
        if line_no in proof_lines and line_no not in contract_lines:
            continue
        norm = normalize_surface_line(raw)
        if norm:
            result.append(norm)
    return result


def semantic_surface_lines(content: str) -> list[str]:
    return [
        line
        for line in (normalize_surface_line(line) for line in content.splitlines())
        if line
    ]


def normalize_surface_line(line: str) -> str:
    stripped = line.strip()
    if not is_event_semantic_line(stripped):
        return ""
    return re.sub(r"\s+", " ", stripped)


def is_event_semantic_line(line: str) -> bool:
    if not is_nontrivial_diff_line(line):
        return False
    if line.startswith("//"):
        return False
    if line.startswith(PROOF_ONLY_PREFIXES) or "assert(" in line:
        return False
    return bool(re.search(r"[A-Za-z0-9_]", line))


def is_nontrivial_diff_line(line: str) -> bool:
    return bool(line and line not in {"{", "}", "};", ");"})


def normalize_code_fragment(content: str) -> str:
    return re.sub(r"\s+", "", content)


def similarity(left: str, right: str) -> float:
    if not left and not right:
        return 1.0
    if not left or not right:
        return 0.0
    return difflib.SequenceMatcher(None, left, right).ratio()


def _remove_line_comments(text: str) -> str:
    return "\n".join(line.split("//", 1)[0] for line in text.splitlines())
