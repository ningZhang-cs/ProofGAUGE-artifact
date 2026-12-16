from __future__ import annotations

import re
from dataclasses import dataclass


THEOREM_HEAD_RE = re.compile(
    r"^\s*(?:(?:Local|Global|Program|Polymorphic)\s+)*"
    r"(?:Theorem|Lemma|Corollary|Proposition|Fact|Example)\s+(?P<name>\w+)\b"
)
PROOF_END_RE = re.compile(r"(?:^|\s)(?:Qed|Defined|Admitted)\.(?:\s|$)")
INLINE_COMMENT_RE = re.compile(r"\(\*.*?\*\)")


@dataclass(frozen=True)
class TheoremBlock:
    theorem_name: str
    start_line: int
    end_line: int
    text: str


class TheoremBlockExtractor:
    def find(self, content: str, theorem_name: str) -> TheoremBlock:
        lines = content.splitlines()
        start = self._find_start(lines, theorem_name)
        end = self._find_end(lines, start)
        block_lines = lines[start : end + 1]
        return TheoremBlock(
            theorem_name=theorem_name,
            start_line=start + 1,
            end_line=end + 1,
            text="\n".join(block_lines),
        )

    def replace(
        self,
        content: str,
        *,
        theorem_name: str,
        statement: str,
        proof: str,
    ) -> str:
        lines = content.splitlines()
        start = self._find_start(lines, theorem_name)
        end = self._find_end(lines, start)
        replacement = _normalize_block(statement, proof).splitlines()
        new_lines = [*lines[:start], *replacement, *lines[end + 1 :]]
        return "\n".join(new_lines) + "\n"

    def replace_statement(
        self,
        content: str,
        *,
        theorem_name: str,
        statement: str,
    ) -> str:
        lines = content.splitlines()
        start = self._find_start(lines, theorem_name)
        end = self._find_end(lines, start)
        block_lines = lines[start : end + 1]
        proof_start = _proof_start_index(block_lines)
        replacement = [
            *statement.strip().splitlines(),
            *block_lines[proof_start:],
        ]
        new_lines = [*lines[:start], *replacement, *lines[end + 1 :]]
        return "\n".join(new_lines) + "\n"

    def truncate_through(self, content: str, theorem_name: str) -> str:
        lines = content.splitlines()
        start = self._find_start(lines, theorem_name)
        end = self._find_end(lines, start)
        del start
        return "\n".join(lines[: end + 1]) + "\n"

    def _find_start(self, lines: list[str], theorem_name: str) -> int:
        for index, line in enumerate(lines):
            match = THEOREM_HEAD_RE.match(line)
            if match and match.group("name") == theorem_name:
                return index
        raise ValueError(f"Theorem not found: {theorem_name}")

    def _find_end(self, lines: list[str], start: int) -> int:
        for index in range(start, len(lines)):
            cleaned = INLINE_COMMENT_RE.sub(" ", lines[index])
            if PROOF_END_RE.search(cleaned):
                return index
        raise ValueError(f"Theorem block starting at line {start + 1} has no end")


def _normalize_block(statement: str, proof: str) -> str:
    statement_text = statement.strip()
    proof_text = proof.strip()
    return f"{statement_text}\n{proof_text}\n"


def _proof_start_index(block_lines: list[str]) -> int:
    for index, line in enumerate(block_lines):
        if re.match(r"^\s*Proof\b", line):
            return index
    return 1
