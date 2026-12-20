from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any


@dataclass
class LoopInfo:
    loop_type: str
    depth: int
    line: int


@dataclass
class LoopAnalysis:
    loop_count: int
    max_nesting_depth: int
    has_nested_loops: bool
    loops: list[LoopInfo] = field(default_factory=list)

    @property
    def estimated_complexity(self) -> str:
        if self.max_nesting_depth == 0:
            return "O(1)"
        if self.max_nesting_depth == 1:
            return "O(n)"
        return f"O(n^{self.max_nesting_depth})"


@dataclass
class CodeChangeResult:
    changed: bool
    change_type: str
    exec_lines_original: int
    exec_lines_optimized: int
    full_diff: bool


@dataclass
class ProofMetrics:
    proof_lines: int = 0
    spec_fn_count: int = 0
    proof_fn_count: int = 0
    exec_fn_count: int = 0
    invariant_count: int = 0
    assert_count: int = 0
    requires_count: int = 0
    ensures_count: int = 0
    decreases_count: int = 0
    lemma_call_count: int = 0
    ghost_var_count: int = 0
    total_lines: int = 0
    exec_lines: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "proof_lines": self.proof_lines,
            "spec_fn_count": self.spec_fn_count,
            "proof_fn_count": self.proof_fn_count,
            "exec_fn_count": self.exec_fn_count,
            "invariant_count": self.invariant_count,
            "assert_count": self.assert_count,
            "requires_count": self.requires_count,
            "ensures_count": self.ensures_count,
            "decreases_count": self.decreases_count,
            "lemma_call_count": self.lemma_call_count,
            "ghost_var_count": self.ghost_var_count,
            "total_lines": self.total_lines,
            "exec_lines": self.exec_lines,
        }


@dataclass
class ProofDelta:
    original: ProofMetrics
    optimized: ProofMetrics

    @property
    def proof_lines_delta(self) -> int:
        return self.optimized.proof_lines - self.original.proof_lines

    @property
    def invariant_delta(self) -> int:
        return self.optimized.invariant_count - self.original.invariant_count

    @property
    def assert_delta(self) -> int:
        return self.optimized.assert_count - self.original.assert_count

    @property
    def lemma_delta(self) -> int:
        return self.optimized.lemma_call_count - self.original.lemma_call_count

    @property
    def spec_fn_delta(self) -> int:
        return self.optimized.spec_fn_count - self.original.spec_fn_count

    @property
    def proof_fn_delta(self) -> int:
        return self.optimized.proof_fn_count - self.original.proof_fn_count

    def to_dict(self) -> dict[str, Any]:
        return {
            "original": self.original.to_dict(),
            "optimized": self.optimized.to_dict(),
            "proof_lines_delta": self.proof_lines_delta,
            "invariant_delta": self.invariant_delta,
            "assert_delta": self.assert_delta,
            "lemma_delta": self.lemma_delta,
            "spec_fn_delta": self.spec_fn_delta,
            "proof_fn_delta": self.proof_fn_delta,
        }




class VerusCodeAnalyzer:
    @staticmethod
    def strip_proof_annotations(content: str) -> str:
        lines = content.split("\n")
        result: list[str] = []
        in_proof_block = False
        proof_brace_depth = 0
        in_spec_fn = False
        in_proof_fn = False
        fn_brace_depth = 0

        for line in lines:
            stripped = line.strip()

            if stripped.startswith("//"):
                continue

            if re.match(r"(?:pub\s+)?spec\s+fn\b", stripped):
                in_spec_fn = True
                fn_brace_depth = 0
            elif re.match(r"(?:pub\s+)?proof\s+fn\b", stripped):
                in_proof_fn = True
                fn_brace_depth = 0

            if in_spec_fn or in_proof_fn:
                fn_brace_depth += stripped.count("{") - stripped.count("}")
                if fn_brace_depth <= 0 and ("{" in stripped or "}" in stripped):
                    in_spec_fn = False
                    in_proof_fn = False
                continue

            if re.match(r"proof\s*\{", stripped):
                in_proof_block = True
                proof_brace_depth = 1
                continue
            if in_proof_block:
                proof_brace_depth += stripped.count("{") - stripped.count("}")
                if proof_brace_depth <= 0:
                    in_proof_block = False
                continue

            proof_prefixes = (
                "assert(",
                "assert ",
                "assume(",
                "admit(",
                "invariant",
                "ensures",
                "requires",
                "decreases",
                "recommends",
                "ghost ",
                "let ghost ",
                "proof ",
                "reveal(",
                "reveal_with_fuel(",
                "broadcast use",
            )
            if any(stripped.startswith(prefix) for prefix in proof_prefixes):
                continue

            if not stripped or stripped.startswith("use ") or stripped == "fn main() {}":
                continue
            if stripped in ("verus! {", "verus!{", "}"):
                continue

            result.append(stripped)

        return "\n".join(result)


    @staticmethod
    def extract_exec_code(content: str) -> str:
        lines = content.split("\n")
        exec_lines: list[str] = []
        in_spec_fn = False
        in_proof_fn = False
        brace_depth = 0

        for line in lines:
            stripped = line.strip()

            if re.match(r"\b(pub\s+)?spec\s+fn\b", stripped):
                in_spec_fn = True
                brace_depth = 0
            elif re.match(r"\b(pub\s+)?proof\s+fn\b", stripped):
                in_proof_fn = True
                brace_depth = 0

            if in_spec_fn or in_proof_fn:
                brace_depth += stripped.count("{") - stripped.count("}")
                if brace_depth <= 0 and ("{" in stripped or "}" in stripped):
                    in_spec_fn = False
                    in_proof_fn = False
                continue

            skip_prefixes = (
                "proof {",
                "proof{",
                "ghost ",
                "assert(",
                "assert ",
                "invariant",
                "ensures",
                "requires",
                "decreases",
                "//",
                "///",
            )
            if any(stripped.startswith(kw) for kw in skip_prefixes):
                continue

            if stripped and not stripped.startswith(("use ", "fn main")):
                exec_lines.append(stripped)

        return "\n".join(exec_lines)


    @staticmethod
    def normalize_code(code: str) -> str:
        lines = code.split("\n")
        normalized = [re.sub(r"\s+", " ", line).strip() for line in lines]
        normalized = [line for line in normalized if line]
        return "\n".join(normalized)


    @classmethod
    def count_loops(cls, content: str) -> LoopAnalysis:
        lines = content.split("\n")
        loops: list[LoopInfo] = []
        current_depth = 0
        max_depth = 0
        total_loops = 0

        brace_stack: list[tuple[str, int]] = []
        brace_depth = 0

        in_spec_fn = False
        in_proof_fn = False
        fn_brace_depth = 0

        for line_num, line in enumerate(lines, 1):
            stripped = line.strip()

            if re.match(r"(?:pub\s+)?spec\s+fn\b", stripped):
                in_spec_fn = True
                fn_brace_depth = 0
            elif re.match(r"(?:pub\s+)?proof\s+fn\b", stripped):
                in_proof_fn = True
                fn_brace_depth = 0

            if in_spec_fn or in_proof_fn:
                fn_brace_depth += stripped.count("{") - stripped.count("}")
                if fn_brace_depth <= 0 and ("{" in stripped or "}" in stripped):
                    in_spec_fn = False
                    in_proof_fn = False
                continue

            if stripped.startswith(("proof {", "proof{")):
                continue
            if stripped.startswith(("//", "invariant", "requires", "ensures", "decreases")):
                continue

            loop_match = re.match(r"\b(for|while)\b", stripped)
            if loop_match:
                loop_type = loop_match.group(1)
                total_loops += 1
                current_depth += 1
                if current_depth > max_depth:
                    max_depth = current_depth
                loops.append(LoopInfo(loop_type=loop_type, depth=current_depth, line=line_num))
                brace_stack.append(("loop", brace_depth))

            open_braces = stripped.count("{")
            close_braces = stripped.count("}")
            brace_depth += open_braces - close_braces

            remaining_closes = close_braces
            while remaining_closes > 0 and brace_stack:
                if brace_depth <= brace_stack[-1][1]:
                    item_type, _ = brace_stack.pop()
                    if item_type == "loop":
                        current_depth = max(0, current_depth - 1)
                remaining_closes -= 1

        has_nested = max_depth > 1
        return LoopAnalysis(
            loop_count=total_loops,
            max_nesting_depth=max_depth,
            has_nested_loops=has_nested,
            loops=loops,
        )


    @classmethod
    def check_code_changed(cls, original_content: str, optimized_content: str) -> CodeChangeResult:
        if cls.normalize_code(original_content) == cls.normalize_code(optimized_content):
            return CodeChangeResult(
                changed=False,
                change_type="no_change",
                exec_lines_original=0,
                exec_lines_optimized=0,
                full_diff=False,
            )

        original_exec = cls.strip_proof_annotations(original_content)
        optimized_exec = cls.strip_proof_annotations(optimized_content)

        original_normalized = cls.normalize_code(original_exec)
        optimized_normalized = cls.normalize_code(optimized_exec)

        exec_lines_original = len([ln for ln in original_normalized.split("\n") if ln.strip()])
        exec_lines_optimized = len([ln for ln in optimized_normalized.split("\n") if ln.strip()])

        if original_normalized == optimized_normalized:
            return CodeChangeResult(
                changed=True,
                change_type="proof_only",
                exec_lines_original=exec_lines_original,
                exec_lines_optimized=exec_lines_optimized,
                full_diff=True,
            )
        else:
            return CodeChangeResult(
                changed=True,
                change_type="algorithmic",
                exec_lines_original=exec_lines_original,
                exec_lines_optimized=exec_lines_optimized,
                full_diff=True,
            )


    @classmethod
    def count_proof_constructs(cls, content: str) -> ProofMetrics:
        metrics = ProofMetrics()
        lines = content.split("\n")
        metrics.total_lines = len(lines)

        in_proof_block = False
        proof_brace_depth = 0
        in_spec_fn = False
        in_proof_fn = False
        fn_brace_depth = 0

        spec_fn_re = re.compile(r"(?:pub\s+)?spec\s+fn\b")
        proof_fn_re = re.compile(r"(?:pub\s+)?proof\s+fn\b")
        exec_fn_re = re.compile(r"(?:pub\s+)?(?:open\s+)?fn\s+\w+\s*[(<]")
        assert_re = re.compile(r"\b(?:assert|assume|admit)\s*[(!({]")
        invariant_re = re.compile(r"\b(?:invariant)\b")
        requires_re = re.compile(r"\brequires\b")
        ensures_re = re.compile(r"\bensures\b")
        decreases_re = re.compile(r"\bdecreases\b")
        reveal_re = re.compile(r"\b(?:reveal|reveal_with_fuel)\s*\(")
        broadcast_re = re.compile(r"\bbroadcast\s+use\b")
        ghost_re = re.compile(r"\b(?:ghost|let\s+ghost)\s+")
        proof_block_re = re.compile(r"proof\s*\{")

        for line in lines:
            stripped = line.strip()

            if stripped.startswith("//"):
                continue

            if spec_fn_re.match(stripped):
                metrics.spec_fn_count += 1
                in_spec_fn = True
                fn_brace_depth = 0

            if proof_fn_re.match(stripped):
                metrics.proof_fn_count += 1
                in_proof_fn = True
                fn_brace_depth = 0

            if in_spec_fn or in_proof_fn:
                metrics.proof_lines += 1
                fn_brace_depth += stripped.count("{") - stripped.count("}")
                if fn_brace_depth <= 0 and ("{" in stripped or "}" in stripped):
                    in_spec_fn = False
                    in_proof_fn = False
                continue

            if proof_block_re.match(stripped):
                in_proof_block = True
                proof_brace_depth = 1
                metrics.proof_lines += 1
                continue
            if in_proof_block:
                proof_brace_depth += stripped.count("{") - stripped.count("}")
                metrics.proof_lines += 1
                if proof_brace_depth <= 0:
                    in_proof_block = False
                continue

            is_any_fn = exec_fn_re.search(stripped)
            is_spec_or_proof = spec_fn_re.match(stripped) or proof_fn_re.match(stripped)
            is_main = re.match(r"fn\s+main\s*\(\s*\)", stripped)
            if is_any_fn and not is_spec_or_proof and not is_main:
                metrics.exec_fn_count += 1

            is_proof_line = False

            if assert_re.search(stripped):
                metrics.assert_count += 1
                is_proof_line = True

            if invariant_re.search(stripped):
                metrics.invariant_count += 1
                is_proof_line = True

            if requires_re.search(stripped):
                metrics.requires_count += 1
                is_proof_line = True

            if ensures_re.search(stripped):
                metrics.ensures_count += 1
                is_proof_line = True

            if decreases_re.search(stripped):
                metrics.decreases_count += 1
                is_proof_line = True

            if reveal_re.search(stripped) or broadcast_re.search(stripped):
                metrics.lemma_call_count += 1
                is_proof_line = True

            if ghost_re.search(stripped):
                metrics.ghost_var_count += 1
                is_proof_line = True

            if is_proof_line:
                metrics.proof_lines += 1

        exec_code = cls.strip_proof_annotations(content)
        metrics.exec_lines = len([ln for ln in exec_code.split("\n") if ln.strip()])

        return metrics

    @classmethod
    def compute_proof_delta(cls, original: str, optimized: str) -> ProofDelta:
        return ProofDelta(
            original=cls.count_proof_constructs(original),
            optimized=cls.count_proof_constructs(optimized),
        )
