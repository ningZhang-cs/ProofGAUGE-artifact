from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any


def _normalize_whitespace(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


@dataclass
class SpecChange:
    function: str
    field: str
    original: str
    optimized: str

    def to_dict(self) -> dict[str, str]:
        return {
            "function": self.function,
            "field": self.field,
            "original": self.original,
            "optimized": self.optimized,
        }


@dataclass
class SpecCheckResult:
    preserved: bool
    functions_checked: int
    changes: list[SpecChange] = field(default_factory=list)
    functions_removed: list[str] = field(default_factory=list)
    details: dict[str, dict[str, bool]] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "preserved": self.preserved,
            "functions_checked": self.functions_checked,
            "changes": [c.to_dict() for c in self.changes],
            "functions_removed": self.functions_removed,
            "details": self.details,
        }


class SpecPreservationChecker:
    _FN_PATTERN = re.compile(
        r"(?:pub(?:\s*\([^)]*\))?\s+)?(?:open\s+|closed\s+)?fn\s+(\w+)\s*(\([^)]*\))"
        r"(?:\s*->\s*(?:\([^)]*\)|\w+(?:<[^>]*>)?))?",
        re.DOTALL,
    )

    @classmethod
    def extract_function_specs(cls, content: str) -> dict[str, dict[str, str]]:
        specs: dict[str, dict[str, str]] = {}

        for match in cls._FN_PATTERN.finditer(content):
            fn_name = match.group(1)
            params = match.group(2)
            match_end = match.end()
            brace_pos = content.find("{", match_end)
            if brace_pos == -1:
                continue
            rest = content[match_end:brace_pos]

            start = match.start()
            prefix = content[max(0, start - 30):start].strip()
            if "spec fn" in prefix or "proof fn" in prefix or "spec" in prefix.split()[-1:]:
                continue
            if fn_name == "main":
                continue

            requires_match = re.search(
                r"\brequires\b(.*?)(?=\b(?:ensures|decreases|recommends)\b|\{|\Z)",
                rest,
                re.DOTALL,
            )
            requires_str = _normalize_whitespace(requires_match.group(1)) if requires_match else ""

            ensures_match = re.search(
                r"\bensures\b(.*?)(?=\b(?:decreases|recommends)\b|\{|\Z)",
                rest,
                re.DOTALL,
            )
            ensures_str = _normalize_whitespace(ensures_match.group(1)) if ensures_match else ""

            sig = _normalize_whitespace(f"fn {fn_name}{params}")
            specs[fn_name] = {
                "requires": requires_str,
                "ensures": ensures_str,
                "signature": sig,
            }

        return specs

    @classmethod
    def check(cls, original_content: str, optimized_content: str) -> SpecCheckResult:
        original_specs = cls.extract_function_specs(original_content)
        optimized_specs = cls.extract_function_specs(optimized_content)

        changes: list[SpecChange] = []
        functions_removed: list[str] = []
        details: dict[str, dict[str, bool]] = {}

        for fn_name, orig_spec in original_specs.items():
            if fn_name not in optimized_specs:
                functions_removed.append(fn_name)
                changes.append(SpecChange(
                    function=fn_name,
                    field="function",
                    original="present",
                    optimized="removed",
                ))
                continue

            opt_spec = optimized_specs[fn_name]

            req_match = orig_spec["requires"] == opt_spec["requires"]
            ens_match = orig_spec["ensures"] == opt_spec["ensures"]
            sig_match = orig_spec["signature"] == opt_spec["signature"]

            details[fn_name] = {
                "requires_match": req_match,
                "ensures_match": ens_match,
                "signature_match": sig_match,
            }

            if not sig_match:
                changes.append(SpecChange(
                    function=fn_name,
                    field="signature",
                    original=orig_spec["signature"],
                    optimized=opt_spec["signature"],
                ))

            if not req_match:
                changes.append(SpecChange(
                    function=fn_name,
                    field="requires",
                    original=orig_spec["requires"],
                    optimized=opt_spec["requires"],
                ))

            if not ens_match:
                changes.append(SpecChange(
                    function=fn_name,
                    field="ensures",
                    original=orig_spec["ensures"],
                    optimized=opt_spec["ensures"],
                ))

        preserved = len(changes) == 0 and len(functions_removed) == 0

        return SpecCheckResult(
            preserved=preserved,
            functions_checked=len(original_specs),
            changes=changes,
            functions_removed=functions_removed,
            details=details,
        )
