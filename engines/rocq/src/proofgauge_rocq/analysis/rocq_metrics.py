from __future__ import annotations

import re
from dataclasses import asdict, dataclass


TACTIC_KEYWORDS = (
    "intro",
    "intros",
    "apply",
    "eapply",
    "exact",
    "assumption",
    "reflexivity",
    "rewrite",
    "simpl",
    "cbn",
    "unfold",
    "destruct",
    "induction",
    "inversion",
    "case",
    "assert",
    "pose",
    "specialize",
    "generalize",
    "split",
    "left",
    "right",
    "exists",
    "constructor",
    "auto",
    "eauto",
    "lia",
    "nia",
    "omega",
    "ring",
    "field",
    "intuition",
    "firstorder",
)

AUTOMATION_TACTICS = (
    "auto",
    "eauto",
    "lia",
    "nia",
    "omega",
    "ring",
    "field",
    "intuition",
    "firstorder",
    "tauto",
    "congruence",
    "crush",
)

SCAFFOLDING_TACTICS = (
    "assert",
    "pose proof",
    "specialize",
    "rewrite",
    "destruct",
    "induction",
    "inversion",
    "remember",
    "set",
    "cut",
    "enough",
)

OPAQUE_TACTICALS = ("try", "repeat", "first", "solve", "now")


@dataclass(frozen=True)
class RocqMetrics:
    total_lines: int
    nonempty_lines: int
    comment_lines: int
    theorem_count: int
    proof_count: int
    proof_lines: int
    statement_lines: int
    tactic_step_count: int
    automation_tactic_count: int
    scaffolding_tactic_count: int
    rewrite_count: int
    assert_count: int
    induction_count: int
    destruct_count: int
    lemma_reference_count: int
    custom_ltac_count: int
    hint_count: int
    import_count: int
    module_count: int
    section_count: int
    opaque_tactical_count: int
    tactical_chain_count: int
    proof_density: float
    automation_opacity_score: int
    structural_scaffold_score: int
    dependency_proxy_score: int

    def to_dict(self) -> dict[str, int | float]:
        return asdict(self)


def count_rocq_metrics(content: str) -> dict[str, int | float]:
    lines = content.splitlines()
    nonempty_lines = sum(1 for line in lines if line.strip())
    comment_lines = sum(1 for line in lines if line.strip().startswith("(*"))
    theorem_count = _count(
        r"\b(?:Theorem|Lemma|Corollary|Proposition|Fact|Example)\s+\w+",
        content,
    )
    proof_count = max(
        _count(r"\bProof\b", content),
        _count(r"\b(?:Qed|Defined|Admitted)\.", content),
    )
    proof_lines = _count_proof_lines(lines)
    statement_lines = max(nonempty_lines - proof_lines, 0)

    tactic_step_count = sum(_count_word(tactic, content) for tactic in TACTIC_KEYWORDS)
    automation_tactic_count = sum(
        _count_word(tactic, content) for tactic in AUTOMATION_TACTICS
    )
    scaffolding_tactic_count = sum(
        _count_phrase(tactic, content) for tactic in SCAFFOLDING_TACTICS
    )
    rewrite_count = _count_word("rewrite", content)
    assert_count = _count_word("assert", content)
    induction_count = _count_word("induction", content)
    destruct_count = _count_word("destruct", content)
    custom_ltac_count = _count(r"\bLtac\s+\w+", content)
    hint_count = _count(r"\bHint\s+", content)
    import_count = _count(r"\b(?:From\s+\S+\s+)?Require\s+Import\b", content)
    module_count = _count(r"\bModule\s+\w+", content)
    section_count = _count(r"\bSection\s+\w+", content)
    opaque_tactical_count = sum(_count_word(tactical, content) for tactical in OPAQUE_TACTICALS)
    tactical_chain_count = content.count(";")
    lemma_reference_count = _count(r"\b(?:apply|eapply|rewrite|pose proof|specialize)\s+\w+", content)

    proof_density = _safe_ratio(proof_lines, max(nonempty_lines, 1))
    automation_opacity_score = (
        automation_tactic_count
        + opaque_tactical_count
        + tactical_chain_count
        + 2 * custom_ltac_count
    )
    structural_scaffold_score = (
        scaffolding_tactic_count
        + assert_count
        + rewrite_count
        + induction_count
        + destruct_count
    )
    dependency_proxy_score = (
        import_count
        + hint_count
        + module_count
        + section_count
        + lemma_reference_count
        + custom_ltac_count
    )

    return RocqMetrics(
        total_lines=len(lines),
        nonempty_lines=nonempty_lines,
        comment_lines=comment_lines,
        theorem_count=theorem_count,
        proof_count=proof_count,
        proof_lines=proof_lines,
        statement_lines=statement_lines,
        tactic_step_count=tactic_step_count,
        automation_tactic_count=automation_tactic_count,
        scaffolding_tactic_count=scaffolding_tactic_count,
        rewrite_count=rewrite_count,
        assert_count=assert_count,
        induction_count=induction_count,
        destruct_count=destruct_count,
        lemma_reference_count=lemma_reference_count,
        custom_ltac_count=custom_ltac_count,
        hint_count=hint_count,
        import_count=import_count,
        module_count=module_count,
        section_count=section_count,
        opaque_tactical_count=opaque_tactical_count,
        tactical_chain_count=tactical_chain_count,
        proof_density=proof_density,
        automation_opacity_score=automation_opacity_score,
        structural_scaffold_score=structural_scaffold_score,
        dependency_proxy_score=dependency_proxy_score,
    ).to_dict()


def delta_metrics(left: dict[str, int | float], right: dict[str, int | float]) -> dict[str, int | float]:
    keys = sorted(set(left) | set(right))
    return {
        f"delta_{key}": _number(right.get(key)) - _number(left.get(key))
        for key in keys
    }


def _count(pattern: str, content: str) -> int:
    return len(re.findall(pattern, content, flags=re.MULTILINE))


def _count_word(word: str, content: str) -> int:
    return _count(rf"\b{re.escape(word)}\b", content)


def _count_phrase(phrase: str, content: str) -> int:
    if " " not in phrase:
        return _count_word(phrase, content)
    return _count(r"\b" + r"\s+".join(map(re.escape, phrase.split())) + r"\b", content)


def _count_proof_lines(lines: list[str]) -> int:
    inside = False
    theorem_seen = False
    count = 0
    for line in lines:
        stripped = line.strip()
        if re.match(r"^(?:Theorem|Lemma|Corollary|Proposition|Fact|Example)\b", stripped):
            theorem_seen = True
            continue
        if re.match(r"^Proof\b", stripped):
            inside = True
            theorem_seen = False
            count += 1
            continue
        if inside or theorem_seen:
            count += 1
            if re.match(r"^(Qed|Defined|Admitted)\.", stripped):
                inside = False
                theorem_seen = False
    return count


def _safe_ratio(numerator: int | float, denominator: int | float) -> float:
    return float(numerator) / float(denominator) if denominator else 0.0


def _number(value: int | float | None) -> float:
    if isinstance(value, bool):
        return float(int(value))
    if isinstance(value, (int, float)):
        return float(value)
    return 0.0
