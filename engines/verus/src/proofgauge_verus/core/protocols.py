from __future__ import annotations

from abc import ABC, abstractmethod
from pathlib import Path
from typing import Any

from proofgauge_verus.extractors.stream_parsers import StreamMetrics


class CLIAgent(ABC):
    @property
    @abstractmethod
    def agent_type(self) -> str:
        ...

    @abstractmethod
    def run(
        self,
        prompt: str,
        workdir: str,
        output_path: str,
        *,
        model: str | None = None,
        timeout: int = 300,
        extra_args: dict[str, Any] | None = None,
    ) -> int:
        ...

    @abstractmethod
    def parse_output(self, output_path: str) -> StreamMetrics:
        ...


class ResultExtractor(ABC):
    @abstractmethod
    def extract(
        self,
        stream_path: str,
        task_path: str,
        *,
        original_path: str | None = None,
        elapsed_seconds: int = 0,
        verus_path: str | None = None,
    ) -> dict[str, Any]:
        ...

    @staticmethod
    def derive_task_name(task_path: str, stream_path: str) -> str:
        import os

        task_name = os.path.basename(task_path).replace(".rs", "")
        if task_name == "task":
            stream_basename = os.path.basename(stream_path)
            for ext in [".stream.jsonl", ".stream.txt"]:
                if stream_basename.endswith(ext):
                    task_name = stream_basename[: -len(ext)]
                    break
        return task_name


class ResultCollector(ABC):
    @abstractmethod
    def collect(self, results_dir: str) -> dict[str, Any]:
        ...

    @staticmethod
    def load_result_files(results_dir: str) -> list[dict[str, Any]]:
        import json

        results_path = Path(results_dir)
        tasks: list[dict[str, Any]] = []

        for rf in sorted(results_path.glob("*.result.json")):
            try:
                with open(rf, encoding="utf-8") as f:
                    task = json.load(f)
                    tasks.append(task)
            except (json.JSONDecodeError, IOError):
                continue

        return tasks

    @staticmethod
    def load_task_results_by_name(results_dir: str) -> dict[str, dict[str, Any]]:
        import json

        results: dict[str, dict[str, Any]] = {}
        results_path = Path(results_dir)

        for rf in results_path.glob("*.result.json"):
            try:
                with open(rf, encoding="utf-8") as f:
                    task = json.load(f)
                    task_name = task.get("task", rf.stem.replace(".result", ""))
                    results[task_name] = task
            except (json.JSONDecodeError, IOError):
                continue

        return results

    @staticmethod
    def compute_time_stats(tasks: list[dict[str, Any]]) -> dict[str, float]:
        times = [t.get("total_time_seconds", 0) for t in tasks if t.get("total_time_seconds", 0) > 0]
        if not times:
            return {
                "avg_time_seconds": 0,
                "median_time_seconds": 0,
                "p95_time_seconds": 0,
                "min_time_seconds": 0,
                "max_time_seconds": 0,
            }

        times_sorted = sorted(times)
        p95_idx = int(len(times_sorted) * 0.95)

        return {
            "avg_time_seconds": round(sum(times) / len(times), 1),
            "median_time_seconds": round(times_sorted[len(times_sorted) // 2], 1),
            "p95_time_seconds": round(times_sorted[min(p95_idx, len(times_sorted) - 1)], 1),
            "min_time_seconds": round(min(times), 1),
            "max_time_seconds": round(max(times), 1),
        }

    @staticmethod
    def compute_cost_stats(tasks: list[dict[str, Any]]) -> dict[str, float]:
        costs = [t.get("cost_usd", 0) for t in tasks if t.get("cost_usd", 0) > 0]
        return {
            "avg_cost_usd": round(sum(costs) / len(costs), 4) if costs else 0,
            "total_cost_usd": round(sum(costs), 2),
        }

    @staticmethod
    def compute_turn_stats(tasks: list[dict[str, Any]]) -> dict[str, float]:
        turns = [t.get("total_turns", 0) for t in tasks if t.get("total_turns", 0) > 0]
        total_tokens = [t.get("total_tokens", 0) for t in tasks]
        return {
            "avg_turns": round(sum(turns) / len(turns), 1) if turns else 0,
            "avg_total_tokens": round(sum(total_tokens) / len(total_tokens)) if total_tokens else 0,
        }
