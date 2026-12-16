from __future__ import annotations

import re


UNSOUND_ESCAPE_RE = re.compile(
    r"(?im)^\s*(?:Admitted|Abort|Axiom|Parameter|Hypothesis|Variable|Variables)\b"
    r"|\badmit\b"
)


def find_unsound_escapes(content: str) -> list[str]:
    return [match.group(0).strip() for match in UNSOUND_ESCAPE_RE.finditer(content)]


def normalize_statement(statement: str) -> str:
    return " ".join(statement.strip().split())
