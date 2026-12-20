from __future__ import annotations

from pathlib import Path
from typing import Any

from proofgauge_verus.analysis.code_analyzer import VerusCodeAnalyzer
from proofgauge_verus.analysis.verus_runner import VerusRunner
from proofgauge_verus.core.protocols import ResultExtractor
from proofgauge_verus.extractors.stream_parsers import (
    CodexTextParser,
    StreamJsonParser,
    detect_format,
)


class VerificationExtractor(ResultExtractor):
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
        verification = runner.verify(task_path)
        timing = verification.timing

        try:
            final_content = Path(task_path).read_text(encoding="utf-8")
        except OSError:
            final_content = ""
        proof_metrics = VerusCodeAnalyzer.count_proof_constructs(final_content)

        task_name = self.derive_task_name(task_path, stream_path)

        result: dict[str, Any] = {
            "task": task_name,
            "verified": verification.verified,
            "verified_count": verification.verified_count,
            "error_count": verification.error_count,
            "verus_error_count": verification.verus_error_count,
            "compilation_error": verification.compilation_error,
            "timeout": verification.timeout or metrics.timed_out,
            "error_types": verification.error_types,
            "total_time_seconds": elapsed_seconds,
            "total_input_tokens": metrics.total_input_tokens,
            "cached_input_tokens": metrics.cached_input_tokens,
            "cache_write_input_tokens": metrics.cache_write_input_tokens,
            "total_output_tokens": metrics.total_output_tokens,
            "reasoning_output_tokens": metrics.reasoning_output_tokens,
            "total_tokens": metrics.total_tokens,
            "non_cached_tokens": metrics.non_cached_tokens,
            "total_turns": metrics.total_turns,
            "tool_calls": metrics.tool_calls,
            "cost_usd": metrics.cost_usd,
            "verification_time_ms": timing.total_ms,
            "smt_time_ms": timing.smt_run_ms,
            "rlimit_count": timing.rlimit_count,
            "per_function_timing": timing.per_function,
            "proof_metrics": proof_metrics.to_dict(),
            "proof_lines": proof_metrics.proof_lines,
            "assert_count": proof_metrics.assert_count,
            "invariant_count": proof_metrics.invariant_count,
            "lemma_call_count": proof_metrics.lemma_call_count,
            "ghost_var_count": proof_metrics.ghost_var_count,
            "proof_fn_count": proof_metrics.proof_fn_count,
            "spec_fn_count": proof_metrics.spec_fn_count,
            "exec_fn_count": proof_metrics.exec_fn_count,
            "exec_lines": proof_metrics.exec_lines,
            "total_lines": proof_metrics.total_lines,
        }

        if metrics.model:
            result["model"] = metrics.model
        if metrics.reasoning_effort:
            result["reasoning_effort"] = metrics.reasoning_effort
        if metrics.codex_cli_version:
            result["codex_cli_version"] = metrics.codex_cli_version
        if metrics.session_id:
            result["session_id"] = metrics.session_id
        if metrics.token_source:
            result["token_source"] = metrics.token_source

        return result
