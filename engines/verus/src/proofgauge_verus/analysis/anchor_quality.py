from __future__ import annotations

import math
import re
from dataclasses import dataclass
from typing import Any

_RUST_WORDS = {
    "admit",
    "assert",
    "assume",
    "bool",
    "by",
    "calc",
    "decreases",
    "else",
    "ensures",
    "exists",
    "false",
    "fn",
    "forall",
    "ghost",
    "if",
    "impl",
    "in",
    "int",
    "let",
    "match",
    "mod",
    "mut",
    "nat",
    "old",
    "open",
    "proof",
    "pub",
    "requires",
    "return",
    "self",
    "Self",
    "spec",
    "struct",
    "tracked",
    "true",
    "u32",
    "u64",
    "usize",
    "verus",
    "while",
}

_EVENT_STOP_WORDS = {
    "add",
    "adding",
    "after",
    "allow",
    "allows",
    "and",
    "behavior",
    "case",
    "change",
    "changed",
    "common",
    "ensure",
    "ensuring",
    "expected",
    "field",
    "for",
    "from",
    "function",
    "into",
    "method",
    "proof",
    "realistic",
    "return",
    "returns",
    "should",
    "spec",
    "support",
    "task",
    "that",
    "the",
    "this",
    "value",
    "values",
    "variant",
    "when",
    "where",
    "with",
}

_ANCHOR_SUPPORT_QUALITY_WEIGHT = 0.5


@dataclass(frozen=True)
class Anchor:
    kind: str
    text: str
    line: int
    function: str | None = None
    function_kind: str | None = None


@dataclass(frozen=True)
class EventContext:
    event_tokens: set[str]
    affected_symbols: set[str]
    old_literals: set[str]
    new_literals: set[str]


def compute_anchor_quality_metrics(
    content: str,
    *,
    event_json: dict[str, Any] | None = None,
    event_patch: str = "",
) -> dict[str, Any]:
    context = event_context_from(event_json or {}, event_patch)
    anchors = extract_anchors(content)
    rows = [_score_anchor(anchor, context) for anchor in anchors]

    explicit = len(anchors)
    relevant = sum(1 for row in rows if row["is_relevant"])
    quality = sum(float(row["quality_score"]) for row in rows)
    alignment = sum(float(row["abstraction_alignment"]) for row in rows)
    substitution = sum(float(row["repair_by_substitution"]) for row in rows)
    low_level = sum(float(row["low_level_penalty"]) for row in rows)
    magic = sum(float(row["magic_constant_penalty"]) for row in rows)
    opaque = sum(float(row["opaque_automation_penalty"]) for row in rows)
    parameterized = sum(1 for row in rows if row["parameterized"])
    reusable = sum(1 for row in rows if row["reusable_semantic_anchor"])
    anchor_support = relevant + _ANCHOR_SUPPORT_QUALITY_WEIGHT * quality

    covered: set[str] = set()
    for row in rows:
        covered.update(row["event_token_hits"])
    anchor_precision = relevant / explicit if explicit else 0.0
    anchor_coverage = (
        len(covered) / len(context.event_tokens) if context.event_tokens else 0.0
    )

    return {
        "explicit_anchor_count": explicit,
        "change_relevant_anchor_count": relevant,
        "anchor_support_score": round(anchor_support, 6),
        "quality_adjusted_anchor_score": round(quality, 6),
        "quality_per_relevant_anchor": round(quality / relevant, 6) if relevant else 0.0,
        "abstraction_alignment_score": round(alignment, 6),
        "repair_by_substitution_score": round(substitution, 6),
        "parameterized_anchor_count": parameterized,
        "parameterized_anchor_share": parameterized / explicit if explicit else 0.0,
        "reusable_semantic_anchor_count": reusable,
        "semantic_anchor_share": reusable / explicit if explicit else 0.0,
        "low_level_expansion_penalty": round(low_level, 6),
        "low_level_anchor_share": round(low_level / explicit, 6) if explicit else 0.0,
        "magic_constant_churn_score": round(magic, 6),
        "opaque_automation_penalty": round(opaque, 6),
        "anchor_precision": anchor_precision,
        "anchor_coverage": anchor_coverage,
        "event_token_count": len(context.event_tokens),
        "old_literal_count": len(context.old_literals),
        "new_literal_count": len(context.new_literals),
        "anchor_details": rows,
    }


def event_context_from(
    event_json: dict[str, Any],
    event_patch: str,
) -> EventContext:
    event_text_parts: list[str] = []
    affected_symbols: set[str] = set()
    for key in ("title", "intent", "expected_behavior", "change_type"):
        event_text_parts.append(str(event_json.get(key) or ""))
    for item in event_json.get("affected_items") or []:
        text = str(item)
        event_text_parts.append(text)
        affected_symbols.update(tokenize_identifiers(text))

    old_lines: list[str] = []
    new_lines: list[str] = []
    for line in event_patch.splitlines():
        if line.startswith("---") or line.startswith("+++") or line.startswith("@@"):
            continue
        if line.startswith("-"):
            old_lines.append(line[1:])
        elif line.startswith("+"):
            new_lines.append(line[1:])
    event_text_parts.extend(old_lines)
    event_text_parts.extend(new_lines)

    return EventContext(
        event_tokens=set().union(*(tokenize_identifiers(part) for part in event_text_parts)),
        affected_symbols=affected_symbols,
        old_literals=_numeric_literals("\n".join(old_lines)),
        new_literals=_numeric_literals("\n".join(new_lines)),
    )


def extract_anchors(content: str) -> list[Anchor]:
    lines = content.splitlines()
    spans = _function_spans(lines)
    anchors: list[Anchor] = []
    seen_lines: set[tuple[int, str]] = set()
    index = 0
    while index < len(lines):
        line_no = index + 1
        stripped = lines[index].strip()
        if not stripped or stripped.startswith("//"):
            index += 1
            continue

        function, function_kind = _function_at(spans, line_no)
        if _PROOF_FN_RE.search(stripped):
            text, end = _collect_contract(lines, index)
            anchors.append(Anchor("proof_contract", text, line_no, function, function_kind))
            index = max(index + 1, end)
            continue

        if _lemma_call_start(stripped):
            text, end = _collect_call(lines, index)
            anchors.append(Anchor("lemma_call", text, line_no, function, function_kind))
            index = max(index + 1, end)
            continue

        kind = _anchor_kind(stripped)
        if kind:
            key = (line_no, kind)
            if key not in seen_lines:
                anchors.append(Anchor(kind, stripped, line_no, function, function_kind))
                seen_lines.add(key)
        index += 1
    return anchors


def tokenize_identifiers(text: str) -> set[str]:
    result: set[str] = set()
    for token in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", text or ""):
        if len(token) <= 1:
            continue
        if token in _RUST_WORDS or token.lower() in _EVENT_STOP_WORDS:
            continue
        result.add(token)
        for part in token.split("_"):
            if (
                len(part) > 2
                and part not in _RUST_WORDS
                and part.lower() not in _EVENT_STOP_WORDS
            ):
                result.add(part)
    return result


_PROOF_FN_RE = re.compile(r"\bproof\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)")
_FN_RE = re.compile(
    r"(?:(?:pub\s+)?(?:open\s+)?(?:spec\s+|proof\s+)?fn)\s+([A-Za-z_][A-Za-z0-9_]*)"
)


def _score_anchor(anchor: Anchor, context: EventContext) -> dict[str, Any]:
    tokens = tokenize_identifiers(anchor.text)
    event_hits = sorted(tokens & context.event_tokens)
    anchor_literals = _numeric_literals(anchor.text)
    old_literal_hits = sorted(anchor_literals & context.old_literals)
    new_literal_hits = sorted(anchor_literals & context.new_literals)
    literal_hits = sorted(set(old_literal_hits) | set(new_literal_hits))
    function_hit = bool(anchor.function and anchor.function in context.affected_symbols)
    relevant = bool(event_hits or literal_hits or function_hit)

    base = _abstraction_base(anchor)
    parameterized = _is_parameterized(anchor)
    reusable = anchor.kind in {"lemma_call", "proof_contract"} and (
        "lemma" in anchor.text or "::" in anchor.text or anchor.kind == "proof_contract"
    )
    low_level = _low_level_penalty(anchor)
    magic = _magic_constant_penalty(anchor)
    opaque = _opaque_penalty(anchor)

    alignment = 0.0
    if relevant and anchor.kind in {"lemma_call", "proof_contract"}:
        focus = len(event_hits) / math.sqrt(max(1, len(tokens)))
        alignment = min(3.0, focus + (0.5 if reusable else 0.0))

    substitution = 0.0
    if context.old_literals and context.new_literals:
        old_hits = _numeric_literals(anchor.text) & context.old_literals
        if old_hits:
            substitution = max(
                0.0,
                _substitution_base(anchor) - 0.35 * low_level - 0.20 * opaque,
            )

    quality = 0.0
    if relevant:
        quality = max(
            0.0,
            base
            + alignment
            + (0.8 if parameterized else 0.0)
            + substitution
            - low_level
            - magic
            - opaque,
        )

    return {
        "kind": anchor.kind,
        "line": anchor.line,
        "function": anchor.function,
        "text": anchor.text,
        "is_relevant": relevant,
        "event_token_hits": event_hits,
        "literal_hits": literal_hits,
        "old_literal_hits": old_literal_hits,
        "new_literal_hits": new_literal_hits,
        "affected_function_hit": function_hit,
        "argument_count": _argument_count(anchor),
        "identifier_count": len(tokens),
        "parameterized": parameterized,
        "reusable_semantic_anchor": reusable,
        "quality_score": round(quality, 6),
        "abstraction_alignment": round(alignment, 6),
        "repair_by_substitution": round(substitution, 6),
        "low_level_penalty": round(low_level, 6),
        "magic_constant_penalty": round(magic, 6),
        "opaque_automation_penalty": round(opaque, 6),
    }


def _abstraction_base(anchor: Anchor) -> float:
    return {
        "lemma_call": 3.0,
        "proof_contract": 2.4,
        "calc": 1.8,
        "assert_by": 1.5,
        "invariant": 1.2,
        "reveal": 1.1,
        "choose": 1.0,
        "assert": 0.8,
    }.get(anchor.kind, 0.6)


def _substitution_base(anchor: Anchor) -> float:
    return {
        "lemma_call": 2.2,
        "proof_contract": 1.6,
        "calc": 1.2,
        "assert_by": 1.0,
        "assert": 0.55,
    }.get(anchor.kind, 0.4)


def _is_parameterized(anchor: Anchor) -> bool:
    text = anchor.text
    if anchor.kind == "proof_contract":
        match = re.search(r"\((.*?)\)", text, flags=re.DOTALL)
        if match:
            return "," in match.group(1) or ":" in match.group(1)
    if anchor.kind == "lemma_call":
        match = re.search(r"\((.*?)\)", text, flags=re.DOTALL)
        if match:
            args = [arg for arg in match.group(1).split(",") if arg.strip()]
            return len(args) >= 2
    return False


def _low_level_penalty(anchor: Anchor) -> float:
    text = anchor.text
    penalty = 0.0
    if anchor.kind in {"assert", "assert_by"}:
        if re.search(r"[%*/+\-]", text):
            penalty += 0.75
        if re.search(r"\[[^\]]+\]|\.(?:subrange|take|skip|len)\s*\(", text):
            penalty += 0.45
        if len(text) > 100:
            penalty += 0.35
    if "nonlinear_arith" in text or "bit_vector" in text:
        penalty += 0.65
    if anchor.kind == "proof_contract":
        params = _contract_params(text)
        extra = [
            param
            for param in params
            if param not in {"i", "j", "k", "e", "x", "y", "n", "result", "segment_id"}
        ]
        penalty += min(0.8, 0.2 * len(extra))
    return penalty


def _magic_constant_penalty(anchor: Anchor) -> float:
    literals = _numeric_literals(anchor.text)
    if not literals:
        return 0.0
    if anchor.kind == "lemma_call":
        return min(0.25, 0.08 * len(literals))
    if anchor.kind == "proof_contract":
        return min(0.35, 0.10 * len(literals))
    return min(0.75, 0.18 * len(literals))


def _opaque_penalty(anchor: Anchor) -> float:
    text = anchor.text
    penalty = 0.0
    if "nonlinear_arith" in text:
        penalty += 0.45
    if "bit_vector" in text:
        penalty += 0.35
    if re.search(r"\bby\s*\{\s*\}", text):
        penalty += 0.5
    return penalty


def _numeric_literals(text: str) -> set[str]:
    literals: set[str] = set()
    for raw in re.findall(r"0x[0-9A-Fa-f_]+|\b\d+[A-Za-z0-9_]*\b", text or ""):
        normalized = raw.replace("_", "")
        normalized = re.sub(r"(u64|u32|usize|int|nat)$", "", normalized)
        literals.add(normalized)
    return literals


def _contract_params(text: str) -> list[str]:
    match = re.search(r"\((.*?)\)", text, flags=re.DOTALL)
    if not match:
        return []
    params = []
    for chunk in match.group(1).split(","):
        name = chunk.split(":", 1)[0].strip()
        if name:
            params.append(name)
    return params


def _argument_count(anchor: Anchor) -> int:
    match = re.search(r"\((.*?)\)", anchor.text, flags=re.DOTALL)
    if not match:
        return 0
    body = match.group(1).strip()
    if not body:
        return 0
    return len([chunk for chunk in body.split(",") if chunk.strip()])


def _anchor_kind(stripped: str) -> str | None:
    if re.search(r"\bassert\s*\([^;]*\)\s+by\b|\bassert\s*\([^;]*\)\s+by\s*\{", stripped):
        return "assert_by"
    if re.search(r"\bassert\s*[(!({]", stripped):
        return "assert"
    if re.search(r"\binvariant\b", stripped):
        return "invariant"
    if re.search(r"\bcalc!?\s*\{", stripped):
        return "calc"
    if re.search(r"\breveal(?:_with_fuel)?\s*\(", stripped):
        return "reveal"
    if re.search(r"\bchoose\s*\|", stripped):
        return "choose"
    return None


def _lemma_call_start(stripped: str) -> bool:
    if _PROOF_FN_RE.search(stripped):
        return False
    return bool(
        re.search(r"(?:\blemma_[A-Za-z0-9_]*|::lemma_[A-Za-z0-9_]*|\bvstd::.*lemma)", stripped)
        and "(" in stripped
    )


def _collect_contract(lines: list[str], start: int) -> tuple[str, int]:
    collected: list[str] = []
    index = start
    while index < len(lines):
        collected.append(lines[index].strip())
        if "{" in lines[index]:
            return "\n".join(collected), index + 1
        index += 1
        if index - start > 20:
            break
    return "\n".join(collected), index


def _collect_call(lines: list[str], start: int) -> tuple[str, int]:
    collected: list[str] = []
    depth = 0
    index = start
    while index < len(lines):
        line = lines[index].strip()
        collected.append(line)
        depth += line.count("(") - line.count(")")
        if (";" in line and depth <= 0) or index - start >= 8:
            return "\n".join(collected), index + 1
        index += 1
    return "\n".join(collected), index


def _function_spans(lines: list[str]) -> list[tuple[int, int, str, str]]:
    spans: list[tuple[int, int, str, str]] = []
    current: tuple[int, str, str] | None = None
    depth = 0
    for index, line in enumerate(lines, start=1):
        match = _FN_RE.search(line)
        if match and current is None:
            kind = "exec"
            if "spec fn" in line:
                kind = "spec"
            elif "proof fn" in line:
                kind = "proof"
            current = (index, match.group(1), kind)
            depth = line.count("{") - line.count("}")
            if depth <= 0 and "{" in line and "}" in line:
                spans.append((index, index, match.group(1), kind))
                current = None
            continue
        if current is not None:
            depth += line.count("{") - line.count("}")
            if depth <= 0 and "}" in line:
                start, name, kind = current
                spans.append((start, index, name, kind))
                current = None
                depth = 0
    if current is not None:
        start, name, kind = current
        spans.append((start, len(lines), name, kind))
    return spans


def _function_at(
    spans: list[tuple[int, int, str, str]],
    line: int,
) -> tuple[str | None, str | None]:
    for start, end, name, kind in spans:
        if start <= line <= end:
            return name, kind
    return None, None
