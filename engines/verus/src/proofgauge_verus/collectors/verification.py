from __future__ import annotations

from typing import Any

from proofgauge_verus.core.protocols import ResultCollector


class VerificationCollector(ResultCollector):
    def collect(self, results_dir: str) -> dict[str, Any]:
        tasks = self.load_result_files(results_dir)

        if not tasks:
            return {"error": f"No result files found in {results_dir}", "total": 0}

        total = len(tasks)
        solved = sum(1 for t in tasks if t.get("verified", False))
        failed = total - solved
        compilation_errors = sum(1 for t in tasks if t.get("compilation_error", False))
        timeouts = sum(1 for t in tasks if t.get("timeout", False))
        agent_success = sum(1 for t in tasks if t.get("agent_success", False))
        code_changed = sum(1 for t in tasks if t.get("code_changed", False))
        verified_after_change = sum(
            1 for t in tasks if t.get("verified_after_change", False)
        )

        time_stats = self.compute_time_stats(tasks)
        cost_stats = self.compute_cost_stats(tasks)
        turn_stats = self.compute_turn_stats(tasks)

        input_tokens = [t.get("total_input_tokens", 0) for t in tasks]
        output_tokens = [t.get("total_output_tokens", 0) for t in tasks]
        avg_input = round(sum(input_tokens) / len(input_tokens)) if input_tokens else 0
        avg_output = round(sum(output_tokens) / len(output_tokens)) if output_tokens else 0

        error_type_counts: dict[str, int] = {}
        for t in tasks:
            if not t.get("verified", False):
                for et in t.get("error_types", []):
                    key = et[:80] if len(et) > 80 else et
                    error_type_counts[key] = error_type_counts.get(key, 0) + 1
        error_type_counts = dict(
            sorted(error_type_counts.items(), key=lambda x: x[1], reverse=True)
        )

        per_project = self._compute_per_project(tasks)

        task_summaries = [
            {
                "task": t.get("task", ""),
                "verified": t.get("verified", False),
                "agent_success": t.get("agent_success"),
                "agent_exit_code": t.get("agent_exit_code"),
                "agent_ran": t.get("agent_ran"),
                "code_changed": t.get("code_changed"),
                "verified_after_change": t.get("verified_after_change"),
                "time_seconds": t.get("total_time_seconds", 0),
                "cost_usd": t.get("cost_usd", 0),
                "turns": t.get("total_turns", 0),
                "total_tokens": t.get("total_tokens", 0),
                "total_input_tokens": t.get("total_input_tokens", 0),
                "total_output_tokens": t.get("total_output_tokens", 0),
                "tool_calls": t.get("tool_calls", 0),
                "error_count": t.get("verus_error_count", 0),
                "verification_time_ms": t.get("verification_time_ms"),
                "smt_time_ms": t.get("smt_time_ms"),
                "rlimit_count": t.get("rlimit_count"),
                "proof_lines": t.get("proof_lines"),
                "assert_count": t.get("assert_count"),
                "invariant_count": t.get("invariant_count"),
                "lemma_call_count": t.get("lemma_call_count"),
                "ghost_var_count": t.get("ghost_var_count"),
                "proof_fn_count": t.get("proof_fn_count"),
                "exec_lines": t.get("exec_lines"),
            }
            for t in tasks
        ]

        summary: dict[str, Any] = {
            "total": total,
            "solved": solved,
            "failed": failed,
            "solved_rate": solved / total if total > 0 else 0,
            "compilation_errors": compilation_errors,
            "timeouts": timeouts,
            "agent_success": agent_success,
            "agent_success_rate": agent_success / total if total > 0 else 0,
            "code_changed": code_changed,
            "code_changed_rate": code_changed / total if total > 0 else 0,
            "verified_after_change": verified_after_change,
            "verified_after_change_rate": (
                verified_after_change / total if total > 0 else 0
            ),
            **time_stats,
            **cost_stats,
            "avg_turns": turn_stats["avg_turns"],
            "avg_input_tokens": avg_input,
            "avg_output_tokens": avg_output,
            "avg_total_tokens": turn_stats["avg_total_tokens"],
            "error_type_distribution": error_type_counts,
            "per_project": per_project,
            "tasks": task_summaries,
        }

        verification_timing = self._compute_value_stats(
            tasks,
            ("verification_time_ms", "smt_time_ms", "rlimit_count"),
            positive_only=True,
        )
        if verification_timing:
            summary["verification_timing"] = verification_timing

        proof_quality = self._compute_value_stats(
            tasks,
            (
                "proof_lines",
                "assert_count",
                "invariant_count",
                "lemma_call_count",
                "ghost_var_count",
                "proof_fn_count",
                "exec_lines",
            ),
        )
        if proof_quality:
            summary["proof_quality"] = proof_quality

        return summary

    @classmethod
    def _compute_value_stats(
        cls,
        tasks: list[dict[str, Any]],
        fields: tuple[str, ...],
        *,
        positive_only: bool = False,
    ) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for field in fields:
            values = [
                t[field]
                for t in tasks
                if isinstance(t.get(field), (int, float))
                and (not positive_only or t[field] > 0)
            ]
            if values:
                result[field] = cls._basic_stats(values)
        return result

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

    @staticmethod
    def _compute_per_project(tasks: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
        per_project: dict[str, dict[str, Any]] = {}

        for t in tasks:
            task_name = t.get("task", "")
            parts = task_name.split("_")
            project = parts[0] if parts else "unknown"
            if "-" in task_name:
                project = task_name.split("-")[0]

            if project not in per_project:
                per_project[project] = {"total": 0, "solved": 0}
            per_project[project]["total"] += 1
            if t.get("verified", False):
                per_project[project]["solved"] += 1

        for p in per_project.values():
            p["rate"] = p["solved"] / p["total"] if p["total"] > 0 else 0

        return per_project
