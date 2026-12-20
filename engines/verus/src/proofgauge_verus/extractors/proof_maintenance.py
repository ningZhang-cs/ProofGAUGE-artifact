from __future__ import annotations

import re
from typing import Any

from proofgauge_verus.analysis.code_analyzer import VerusCodeAnalyzer
from proofgauge_verus.analysis.code_differ import CodeChangeDiffer
from proofgauge_verus.analysis.spec_checker import SpecPreservationChecker
from proofgauge_verus.analysis.verus_runner import VerusResult, VerusRunner
from proofgauge_verus.core.protocols import ResultExtractor
from proofgauge_verus.extractors.stream_parsers import (
    CodexTextParser,
    StreamJsonParser,
    detect_format,
)

_UNSOUND_RE = re.compile(r"\b(?:assume|admit)\s*\(")


class ProofMaintenanceExtractor(ResultExtractor):
    def __init__(self, verus_runner: VerusRunner | None = None):
        self._verus_runner = verus_runner

    def _get_runner(self, verus_path: str | None) -> VerusRunner:
        if self._verus_runner:
            return self._verus_runner
        return VerusRunner(verus_path=verus_path)

    def extract(
        self,
        stream_path: str,
        task_path: str,
        *,
        original_path: str | None = None,
        elapsed_seconds: int = 0,
        verus_path: str | None = None,
    ) -> dict[str, Any]:

        fmt = detect_format(stream_path)
        if fmt == "json":
            metrics = StreamJsonParser.parse(stream_path)
        else:
            metrics = CodexTextParser.parse(stream_path)

        runner = self._get_runner(verus_path)
        baseline_verification = (
            runner.verify(original_path) if original_path else VerusResult()
        )
        final_verification = runner.verify(task_path)

        original_content = self._read_file(original_path)
        final_content = self._read_file(task_path)

        spec_result = SpecPreservationChecker.check(
            original_content,
            final_content,
        ) if original_content and final_content else None
        code_result = CodeChangeDiffer.diff(
            original_content,
            final_content,
        ) if original_content and final_content else None
        proof_delta = VerusCodeAnalyzer.compute_proof_delta(
            original_content,
            final_content,
        ) if original_content and final_content else None

        spec_preserved = bool(spec_result and spec_result.preserved)
        code_changed = bool(code_result and code_result.changed)
        change_type = code_result.change_type if code_result else "no_change"
        proof_only_change = change_type == "proof_only"
        no_assume_admit = not bool(_UNSOUND_RE.search(final_content))

        proof_burden_improved = False
        if proof_delta:
            proof_burden_improved = any(
                delta < 0
                for delta in (
                    proof_delta.proof_lines_delta,
                    proof_delta.invariant_delta,
                    proof_delta.assert_delta,
                    proof_delta.lemma_delta,
                    proof_delta.proof_fn_delta,
                )
            )

        baseline_timing = baseline_verification.timing
        final_timing = final_verification.timing
        verification_time_delta_ms = final_timing.total_ms - baseline_timing.total_ms
        smt_time_delta_ms = final_timing.smt_run_ms - baseline_timing.smt_run_ms
        rlimit_delta = final_timing.rlimit_count - baseline_timing.rlimit_count
        verifier_cost_improved = any(
            delta < 0
            for delta in (
                verification_time_delta_ms,
                smt_time_delta_ms,
                rlimit_delta,
            )
            if delta != 0
        )

        accepted_improvement = (
            final_verification.verified
            and spec_preserved
            and code_changed
            and proof_only_change
            and no_assume_admit
            and (proof_burden_improved or verifier_cost_improved)
        )

        task_name = self.derive_task_name(task_path, stream_path)
        result: dict[str, Any] = {
            "task": task_name,
            "verified": final_verification.verified,
            "verified_count": final_verification.verified_count,
            "error_count": final_verification.error_count,
            "verus_error_count": final_verification.verus_error_count,
            "compilation_error": final_verification.compilation_error,
            "timeout": final_verification.timeout or metrics.timed_out,
            "error_types": final_verification.error_types,
            "total_time_seconds": elapsed_seconds,
            "total_input_tokens": metrics.total_input_tokens,
            "total_output_tokens": metrics.total_output_tokens,
            "total_tokens": metrics.total_tokens,
            "total_turns": metrics.total_turns,
            "tool_calls": metrics.tool_calls,
            "cost_usd": metrics.cost_usd,
            "baseline_verified": baseline_verification.verified,
            "baseline_verification_time_ms": baseline_timing.total_ms,
            "baseline_smt_time_ms": baseline_timing.smt_run_ms,
            "baseline_rlimit_count": baseline_timing.rlimit_count,
            "verification_time_ms": final_timing.total_ms,
            "smt_time_ms": final_timing.smt_run_ms,
            "rlimit_count": final_timing.rlimit_count,
            "verification_time_delta_ms": verification_time_delta_ms,
            "smt_time_delta_ms": smt_time_delta_ms,
            "rlimit_delta": rlimit_delta,
            "per_function_timing": final_timing.per_function,
            "spec_preserved": spec_preserved,
            "spec_changes": [c.to_dict() for c in spec_result.changes]
            if spec_result
            else [],
            "code_changed": code_changed,
            "change_type": change_type,
            "proof_only_change": proof_only_change,
            "no_assume_admit": no_assume_admit,
            "proof_burden_improved": proof_burden_improved,
            "verifier_cost_improved": verifier_cost_improved,
            "accepted_improvement": accepted_improvement,
            "proof_maintenance_success": accepted_improvement,
            "proof_delta": proof_delta.to_dict() if proof_delta else None,
            "proof_lines_delta": proof_delta.proof_lines_delta if proof_delta else None,
            "invariant_delta": proof_delta.invariant_delta if proof_delta else None,
            "assert_delta": proof_delta.assert_delta if proof_delta else None,
            "lemma_delta": proof_delta.lemma_delta if proof_delta else None,
            "proof_fn_delta": proof_delta.proof_fn_delta if proof_delta else None,
        }

        if metrics.model:
            result["model"] = metrics.model
        if metrics.session_id:
            result["session_id"] = metrics.session_id

        return result

    @staticmethod
    def _read_file(path: str | None) -> str:
        if not path:
            return ""
        try:
            with open(path, encoding="utf-8") as f:
                return f.read()
        except FileNotFoundError:
            return ""
