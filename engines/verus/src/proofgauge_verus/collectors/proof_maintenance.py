from __future__ import annotations

from typing import Any

from proofgauge_verus.core.protocols import ResultCollector


class ProofMaintenanceCollector(ResultCollector):
    def collect(self, results_dir: str) -> dict[str, Any]:
        tasks = self.load_result_files(results_dir)
        if not tasks:
            return {"error": f"No result files found in {results_dir}", "total": 0}

        total = len(tasks)
        verified_count = sum(1 for t in tasks if t.get("verified", False))
        compilation_errors = sum(1 for t in tasks if t.get("compilation_error", False))
        timeouts = sum(1 for t in tasks if t.get("timeout", False))
        spec_preserved_count = sum(1 for t in tasks if t.get("spec_preserved", False))
        code_changed_count = sum(1 for t in tasks if t.get("code_changed", False))
        proof_only_count = sum(1 for t in tasks if t.get("proof_only_change", False))
        no_assume_admit_count = sum(1 for t in tasks if t.get("no_assume_admit", False))
        burden_improved_count = sum(
            1 for t in tasks if t.get("proof_burden_improved", False)
        )
        verifier_cost_improved_count = sum(
            1 for t in tasks if t.get("verifier_cost_improved", False)
        )
        accepted_count = sum(1 for t in tasks if t.get("accepted_improvement", False))
        agent_success_count = sum(1 for t in tasks if t.get("agent_success", False))
        verified_after_change_count = sum(
            1 for t in tasks if t.get("verified_after_change", False)
        )

        change_types: dict[str, int] = {
            "no_change": 0,
            "proof_only": 0,
            "algorithmic": 0,
        }
        for t in tasks:
            change_type = t.get("change_type", "no_change")
            change_types[change_type] = change_types.get(change_type, 0) + 1

        summary: dict[str, Any] = {
            "total": total,
            "verified": verified_count,
            "verification_rate": round(verified_count / total, 4) if total else 0,
            "solved": accepted_count,
            "solved_rate": round(accepted_count / total, 4) if total else 0,
            "compilation_errors": compilation_errors,
            "timeouts": timeouts,
            **self.compute_time_stats(tasks),
            **self.compute_cost_stats(tasks),
            **self.compute_turn_stats(tasks),
            "spec_preserved": spec_preserved_count,
            "spec_preservation_rate": (
                round(spec_preserved_count / total, 4) if total else 0
            ),
            "code_changed": code_changed_count,
            "code_change_rate": round(code_changed_count / total, 4) if total else 0,
            "proof_only_change": proof_only_count,
            "proof_only_change_rate": (
                round(proof_only_count / total, 4) if total else 0
            ),
            "no_assume_admit": no_assume_admit_count,
            "no_assume_admit_rate": (
                round(no_assume_admit_count / total, 4) if total else 0
            ),
            "proof_burden_improved": burden_improved_count,
            "proof_burden_improved_rate": (
                round(burden_improved_count / total, 4) if total else 0
            ),
            "verifier_cost_improved": verifier_cost_improved_count,
            "verifier_cost_improved_rate": (
                round(verifier_cost_improved_count / total, 4) if total else 0
            ),
            "accepted_improvement": accepted_count,
            "accepted_improvement_rate": (
                round(accepted_count / total, 4) if total else 0
            ),
            "proof_maintenance_success": accepted_count,
            "proof_maintenance_success_rate": (
                round(accepted_count / total, 4) if total else 0
            ),
            "agent_success": agent_success_count,
            "agent_success_rate": (
                round(agent_success_count / total, 4) if total else 0
            ),
            "verified_after_change": verified_after_change_count,
            "change_type_distribution": change_types,
            "verification_regression": sum(
                1
                for t in tasks
                if t.get("code_changed", False) and not t.get("verified", False)
            ),
            "tasks": [self._task_summary(t) for t in tasks],
        }

        proof_stats = self._compute_delta_stats(tasks)
        if proof_stats:
            summary["proof_stats"] = proof_stats

        timing_stats = self._compute_verification_timing_stats(tasks)
        if timing_stats:
            summary["verification_timing"] = timing_stats

        return summary

    @staticmethod
    def _task_summary(t: dict[str, Any]) -> dict[str, Any]:
        return {
            "task": t.get("task", ""),
            "verified": t.get("verified", False),
            "accepted_improvement": t.get("accepted_improvement", False),
            "proof_maintenance_success": t.get("proof_maintenance_success", False),
            "spec_preserved": t.get("spec_preserved", False),
            "code_changed": t.get("code_changed", False),
            "proof_only_change": t.get("proof_only_change", False),
            "no_assume_admit": t.get("no_assume_admit", False),
            "change_type": t.get("change_type", "no_change"),
            "time_seconds": t.get("total_time_seconds", 0),
            "cost_usd": t.get("cost_usd", 0),
            "turns": t.get("total_turns", 0),
            "total_tokens": t.get("total_tokens", 0),
            "total_input_tokens": t.get("total_input_tokens", 0),
            "total_output_tokens": t.get("total_output_tokens", 0),
            "tool_calls": t.get("tool_calls", 0),
            "error_count": t.get("error_count", 0),
            "verification_time_ms": t.get("verification_time_ms"),
            "smt_time_ms": t.get("smt_time_ms"),
            "rlimit_count": t.get("rlimit_count"),
            "verification_time_delta_ms": t.get("verification_time_delta_ms"),
            "smt_time_delta_ms": t.get("smt_time_delta_ms"),
            "rlimit_delta": t.get("rlimit_delta"),
            "proof_lines_delta": t.get("proof_lines_delta"),
            "invariant_delta": t.get("invariant_delta"),
            "assert_delta": t.get("assert_delta"),
            "lemma_delta": t.get("lemma_delta"),
        }

    @staticmethod
    def _basic_stats(values: list[int | float]) -> dict[str, float]:
        if not values:
            return {"mean": 0, "median": 0, "p95": 0, "min": 0, "max": 0}
        s = sorted(values)
        p95_idx = min(int(len(s) * 0.95), len(s) - 1)
        return {
            "mean": round(sum(s) / len(s), 1),
            "median": round(s[len(s) // 2], 1),
            "p95": round(s[p95_idx], 1),
            "min": round(min(s), 1),
            "max": round(max(s), 1),
        }

    @classmethod
    def _compute_verification_timing_stats(
        cls,
        tasks: list[dict[str, Any]],
    ) -> dict[str, Any] | None:
        fields = {
            "verification_time_ms": "verification_time_ms",
            "smt_time_ms": "smt_time_ms",
            "rlimit_count": "rlimit_count",
            "verification_time_delta_ms": "verification_time_delta_ms",
            "smt_time_delta_ms": "smt_time_delta_ms",
            "rlimit_delta": "rlimit_delta",
        }
        result: dict[str, Any] = {}
        for output_key, field in fields.items():
            values = [
                t[field]
                for t in tasks
                if t.get(field) is not None
            ]
            if values:
                result[output_key] = cls._basic_stats(values)
        return result or None

    @staticmethod
    def _compute_delta_stats(tasks: list[dict[str, Any]]) -> dict[str, Any] | None:
        result: dict[str, Any] = {}
        fields = (
            ("proof_lines_delta", "proof_lines"),
            ("invariant_delta", "invariant"),
            ("assert_delta", "assert"),
            ("lemma_delta", "lemma"),
        )
        for field, label in fields:
            deltas = [t[field] for t in tasks if t.get(field) is not None]
            if not deltas:
                continue
            result[f"avg_{label}_delta"] = round(sum(deltas) / len(deltas), 1)
            result[f"{label}_increased"] = sum(1 for d in deltas if d > 0)
            result[f"{label}_decreased"] = sum(1 for d in deltas if d < 0)
            result[f"{label}_unchanged"] = sum(1 for d in deltas if d == 0)
        return result or None
