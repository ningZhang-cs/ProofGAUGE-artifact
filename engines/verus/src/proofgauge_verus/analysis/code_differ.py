from __future__ import annotations

from proofgauge_verus.analysis.code_analyzer import CodeChangeResult, VerusCodeAnalyzer


class CodeChangeDiffer:
    @staticmethod
    def diff(original_content: str, optimized_content: str) -> CodeChangeResult:
        return VerusCodeAnalyzer.check_code_changed(original_content, optimized_content)
