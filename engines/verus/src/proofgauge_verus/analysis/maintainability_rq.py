from __future__ import annotations

import csv
import hashlib
import itertools
import json
import math
import re
import shutil
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Protocol

from proofgauge_verus.agents.factory import AgentFactory
from proofgauge_verus.analysis.maintainability_metrics import count_maintainability_metrics
from proofgauge_verus.analysis.verus_runner import VerusRunner
from proofgauge_verus.analysis.repair_features import _normalized_proof_hash
from proofgauge_verus.core.config import AgentConfig, ExperimentConfig, VerusConfig
from proofgauge_verus.core.enums import AgentType
from proofgauge_verus.extractors.verification import VerificationExtractor
from proofgauge_verus.runner.experiment_runner import ExperimentRunner
from proofgauge_verus.runner.prompts import PromptBuilder
from proofgauge_verus.runner.task_runner import TaskRunner
from proofgauge_verus.runner.workspace import WorkspaceManager

DEFAULT_RQ_OUTPUT = "datasets/maintainability-rq"
DEFAULT_RQ_DATASET = "benchmarks/verusage-maintainability-sampled-100"
RQ_METRICS = [
    "proof_lines",
    "proof_density",
    "proof_exec_ratio",
    "assert_count_precise",
    "assert_by_count",
    "invariant_count",
    "proof_atom_count",
    "proof_burden_score",
    "smt_fragility_score",
    "locality_proxy_score",
    "dependency_proxy_score",
    "forall_count",
    "exists_count",
    "trigger_count",
    "subrange_count",
    "extensional_eq_count",
    "external_body_count",
    "rlimit_attr_count",
    "macro_rules_count",
    "verification_time_ms",
    "smt_time_ms",
    "rlimit_count",
]
RQ_METRIC_FAMILIES = {
    "proof_loc": ["proof_lines"],
    "proof_burden": [
        "proof_burden_score",
        "proof_atom_count",
        "assert_count_precise",
        "assert_by_count",
        "invariant_count",
    ],
    "smt_fragility": [
        "smt_fragility_score",
        "forall_count",
        "exists_count",
        "trigger_count",
        "subrange_count",
        "extensional_eq_count",
    ],
    "verifier_cost": ["verification_time_ms", "smt_time_ms", "rlimit_count"],
    "locality": ["locality_proxy_score"],
    "dependency_locality": [
        "dependency_proxy_score",
        "external_body_count",
        "rlimit_attr_count",
        "macro_rules_count",
    ],
}


@dataclass(frozen=True)
class RQ1RunConfig:
    dataset_dir: Path
    output_dir: Path
    samples: int = 3
    agent_type: str = "codex-cli"
    model: str | None = "gpt-5.5"
    output_model_label: str = "codex-gpt55"
    reasoning_effort: str | None = "high"
    task_timeout_seconds: int = 300
    verus_timeout_seconds: int = 90
    parallel: int = 1
    task_limit: int | None = None
    task_name: str | None = None
    verus_path: str | None = None
    force: bool = True


@dataclass(frozen=True)
class RQ1CandidateCompletionConfig:
    dataset_dir: Path
    output_dir: Path
    task_names: list[str]
    samples: int = 1
    agent_type: str = "codex-cli"
    model: str | None = "gpt-5.5"
    output_model_label: str = "codex-gpt55"
    reasoning_effort: str | None = "high"
    task_timeout_seconds: int = 300
    verus_timeout_seconds: int = 90
    parallel: int = 1
    verus_path: str | None = None
    force: bool = True
    run_label: str | None = None


@dataclass(frozen=True)
class PairBuildConfig:
    variants_path: Path
    output_dir: Path
    max_pairs_per_task: int | None = None
    include_ties: bool = True


class PreferenceJudge(Protocol):
    @property
    def kind(self) -> str:
        ...

    def judge(self, pair: dict[str, Any]) -> dict[str, Any]:
        ...


class RQ1SampleRunner:
    def __init__(self, project_root: Path):
        self.project_root = project_root

    def run(self, config: RQ1RunConfig) -> dict[str, Any]:
        config.output_dir.mkdir(parents=True, exist_ok=True)
        tasks_dir = self._prepare_tasks(config)
        task_config_path = _path_for_config(tasks_dir, self.project_root)
        result_dirs: list[str] = []

        for sample in range(1, config.samples + 1):
            experiment_name = f"{config.output_dir.name}-sample-{sample:02d}"
            exp_config = ExperimentConfig(
                name=experiment_name,
                skills_config="none",
                tasks_dir=str(task_config_path),
                agent=AgentConfig(
                    type=config.agent_type, model=config.model, reasoning_effort=config.reasoning_effort
                ),
                verus=VerusConfig(
                    path=config.verus_path,
                    timeout_seconds=config.verus_timeout_seconds,
                ),
                parallel=config.parallel,
                task_timeout_seconds=config.task_timeout_seconds,
                max_retries=1,
                force=config.force,
                output_model_label=config.output_model_label,
            )
            runner = ExperimentRunner.from_config(exp_config, self.project_root)
            runner.run(self.project_root)
            result_dirs.append(
                str(self.project_root / "results" / exp_config.output_dir_name)
            )

        manifest = {
            "name": config.output_dir.name,
            "dataset_dir": str(config.dataset_dir),
            "tasks_dir": str(tasks_dir),
            "samples": config.samples,
            "agent_type": config.agent_type,
            "model": config.model,
            "reasoning_effort": config.reasoning_effort,
            "output_model_label": config.output_model_label,
            "task_timeout_seconds": config.task_timeout_seconds,
            "verus_timeout_seconds": config.verus_timeout_seconds,
            "parallel": config.parallel,
            "result_dirs": result_dirs,
        }
        _write_json(config.output_dir / "rq1_runs.json", manifest)
        return manifest

    def _prepare_tasks(self, config: RQ1RunConfig) -> Path:
        source = self.project_root / config.dataset_dir
        if not source.is_dir():
            raise FileNotFoundError(f"Dataset not found: {source}")

        task_files = sorted(source.glob("*.rs"))
        if config.task_name:
            task_files = [
                path
                for path in task_files
                if path.stem == config.task_name or path.name == config.task_name
            ]
        if config.task_limit is not None:
            task_files = task_files[: config.task_limit]
        if not task_files:
            raise ValueError("No task files selected for RQ1 sample run.")

        tasks_dir = config.output_dir / "tasks"
        if tasks_dir.exists():
            shutil.rmtree(tasks_dir)
        tasks_dir.mkdir(parents=True)
        for task_file in task_files:
            shutil.copy2(task_file, tasks_dir / task_file.name)
        return tasks_dir


class RQ1CandidateCompletionRunner:
    def __init__(self, project_root: Path):
        self.project_root = project_root

    def run(self, config: RQ1CandidateCompletionConfig) -> dict[str, Any]:
        if not config.task_names:
            raise ValueError("No tasks selected for candidate completion.")
        config.output_dir.mkdir(parents=True, exist_ok=True)
        run_label = config.run_label or datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
        tasks_dir = self._prepare_tasks(config, run_label)
        task_config_path = _path_for_config(tasks_dir, self.project_root)

        previous_manifest = _read_json(config.output_dir / "rq1_runs.json")
        result_dirs = [
            str(path)
            for path in previous_manifest.get("result_dirs", [])
            if Path(str(path)).is_dir()
        ]
        new_result_dirs: list[str] = []

        for sample in range(1, config.samples + 1):
            experiment_name = (
                f"{config.output_dir.name}-candidate-{run_label}-{sample:02d}"
            )
            exp_config = ExperimentConfig(
                name=experiment_name,
                skills_config="none",
                tasks_dir=str(task_config_path),
                agent=AgentConfig(
                    type=config.agent_type, model=config.model, reasoning_effort=config.reasoning_effort
                ),
                verus=VerusConfig(
                    path=config.verus_path,
                    timeout_seconds=config.verus_timeout_seconds,
                ),
                parallel=config.parallel,
                task_timeout_seconds=config.task_timeout_seconds,
                max_retries=1,
                force=config.force,
                output_model_label=config.output_model_label,
            )
            runner = ExperimentRunner.from_config(exp_config, self.project_root)
            runner.run(self.project_root)
            new_result_dirs.append(
                str(self.project_root / "results" / exp_config.output_dir_name)
            )

        merged_result_dirs = _unique_existing_paths([*result_dirs, *new_result_dirs])
        manifest = {
            **previous_manifest,
            "name": config.output_dir.name,
            "dataset_dir": str(config.dataset_dir),
            "tasks_dir": str(tasks_dir),
            "samples": previous_manifest.get("samples", config.samples),
            "additional_candidate_samples": (
                int(previous_manifest.get("additional_candidate_samples", 0))
                + config.samples
            ),
            "agent_type": config.agent_type,
            "model": config.model,
            "reasoning_effort": config.reasoning_effort,
            "output_model_label": config.output_model_label,
            "task_timeout_seconds": config.task_timeout_seconds,
            "verus_timeout_seconds": config.verus_timeout_seconds,
            "parallel": config.parallel,
            "result_dirs": merged_result_dirs,
            "candidate_jobs": [
                *previous_manifest.get("candidate_jobs", []),
                {
                    "run_label": run_label,
                    "task_names": config.task_names,
                    "samples": config.samples,
                    "result_dirs": new_result_dirs,
                },
            ],
        }
        _write_json(config.output_dir / "rq1_runs.json", manifest)

        payload = RQ1VariantCollector().collect(
            [Path(path) for path in merged_result_dirs],
            config.output_dir,
        )
        return {
            "manifest": manifest,
            "summary": payload["summary"],
            "new_result_dirs": new_result_dirs,
        }

    def _prepare_tasks(self, config: RQ1CandidateCompletionConfig, run_label: str) -> Path:
        source = self.project_root / config.dataset_dir
        if not source.is_dir():
            raise FileNotFoundError(f"Dataset not found: {source}")

        tasks_dir = config.output_dir / "candidate_inputs" / run_label
        if tasks_dir.exists():
            shutil.rmtree(tasks_dir)
        tasks_dir.mkdir(parents=True)

        copied: list[str] = []
        for task_name in config.task_names:
            filename = task_name if task_name.endswith(".rs") else f"{task_name}.rs"
            task_path = source / filename
            if not task_path.is_file():
                raise FileNotFoundError(f"Selected task not found: {task_path}")
            shutil.copy2(task_path, tasks_dir / task_path.name)
            copied.append(task_path.stem)
        _write_json(tasks_dir / "task_selection.json", {"tasks": copied})
        return tasks_dir


class RQ1VariantCollector:
    def collect(
        self,
        result_dirs: list[Path],
        output_dir: Path,
    ) -> dict[str, Any]:
        output_dir.mkdir(parents=True, exist_ok=True)
        variants: list[dict[str, Any]] = []

        for result_dir in result_dirs:
            for result_path in sorted(result_dir.glob("*.result.json")):
                result = _read_json(result_path)
                task = str(result.get("task") or result_path.name.removesuffix(".result.json"))
                final_path = result_dir / f"{task}.final.rs"
                if not final_path.is_file():
                    continue
                content = final_path.read_text(encoding="utf-8")
                verifier = {
                    "verified": result.get("verified"),
                    "verification_time_ms": result.get("verification_time_ms"),
                    "smt_time_ms": result.get("smt_time_ms"),
                    "rlimit_count": result.get("rlimit_count"),
                }
                metrics = count_maintainability_metrics(content, verifier=verifier)
                variants.append({
                    "variant_id": _variant_id(result_dir, task),
                    "task": task,
                    "verified": bool(result.get("verified", False)),
                    "source_result_dir": str(result_dir),
                    "result_path": str(result_path),
                    "final_path": str(final_path),
                    "agent_success": result.get("agent_success"),
                    "timeout": result.get("timeout"),
                    "total_time_seconds": result.get("total_time_seconds", 0),
                    "cost_usd": result.get("cost_usd", 0),
                    "total_tokens": result.get("total_tokens", 0),
                    "total_turns": result.get("total_turns", 0),
                    "metrics": metrics,
                })

        summary = self._summarize(variants)
        payload = {"variants": variants, "summary": summary}
        _write_json(output_dir / "variants.json", payload)
        _write_variant_csv(output_dir / "variants.csv", variants)
        _write_json(output_dir / "rq1_variance.json", summary)
        return payload

    def _summarize(self, variants: list[dict[str, Any]]) -> dict[str, Any]:
        verified = [item for item in variants if item["verified"]]
        by_task: dict[str, list[dict[str, Any]]] = {}
        for item in verified:
            by_task.setdefault(item["task"], []).append(item)

        task_summaries: list[dict[str, Any]] = []
        for task, items in sorted(by_task.items()):
            metric_stats: dict[str, Any] = {}
            for metric in RQ_METRICS:
                values = [
                    item["metrics"][metric]
                    for item in items
                    if isinstance(item["metrics"].get(metric), int | float)
                ]
                if values:
                    metric_stats[metric] = _stats(values)
            task_summaries.append({
                "task": task,
                "verified_variants": len(items),
                "metrics": metric_stats,
            })

        multi_variant_tasks = [
            item for item in task_summaries if item["verified_variants"] >= 2
        ]
        return {
            "total_variants": len(variants),
            "verified_variants": len(verified),
            "tasks_total": len({item["task"] for item in variants}),
            "tasks_with_verified_variant": len(by_task),
            "tasks_with_two_or_more_verified_variants": len(multi_variant_tasks),
            "task_summaries": task_summaries,
        }


class RQ2PairBuilder:
    def build(self, config: PairBuildConfig) -> dict[str, Any]:
        payload = _read_json(config.variants_path)
        variants = [
            item for item in payload.get("variants", [])
            if item.get("verified") and Path(str(item.get("final_path", ""))).is_file()
        ]
        by_task: dict[str, list[dict[str, Any]]] = {}
        for item in variants:
            by_task.setdefault(str(item["task"]), []).append(item)

        if config.output_dir.exists():
            shutil.rmtree(config.output_dir)
        pairs_dir = config.output_dir / "pairs"
        pairs_dir.mkdir(parents=True)

        pairs: list[dict[str, Any]] = []
        judge_manifest: list[dict[str, Any]] = []
        skipped_identical_pairs = 0
        for task, items in sorted(by_task.items()):
            distinct = {}
            for item in sorted(items, key=lambda x: x["variant_id"]):
                digest = _normalized_proof_hash(Path(item["final_path"]).read_text())
                distinct.setdefault(digest, item)
            skipped_identical_pairs += math.comb(len(items), 2) - math.comb(len(distinct), 2)
            emitted = 0
            for left, right in itertools.combinations(distinct.values(), 2):
                if config.max_pairs_per_task is not None and emitted >= config.max_pairs_per_task:
                    break
                emitted += 1
                pair_id = _safe_id(f"{task}__{left['variant_id']}__{right['variant_id']}")
                pair_dir = pairs_dir / pair_id
                pair_dir.mkdir()
                left_is_a = _stable_bool(pair_id)
                a, b = (left, right) if left_is_a else (right, left)
                variant_a_path = pair_dir / "variant_a.rs"
                variant_b_path = pair_dir / "variant_b.rs"
                shutil.copy2(a["final_path"], variant_a_path)
                shutil.copy2(b["final_path"], variant_b_path)
                pair = self._pair_record(
                    pair_id,
                    task,
                    a,
                    b,
                    variant_a_path,
                    variant_b_path,
                )
                _write_json(pair_dir / "pair.json", pair)
                pairs.append(pair)
                judge_manifest.append({
                    "pair_id": pair_id,
                    "task": task,
                    "variant_a_path": str(variant_a_path),
                    "variant_b_path": str(variant_b_path),
                    "rubric": [
                        "easier to understand",
                        "less redundant proof scaffolding",
                        "more local proof structure",
                        "fewer SMT-fragile constructs",
                        "easier to repair after small changes",
                    ],
                })

        manifest = {
            "name": config.output_dir.name,
            "source_variants": str(config.variants_path),
            "pair_count": len(pairs),
            "tasks_with_pairs": len({pair["task"] for pair in pairs}),
            "max_pairs_per_task": config.max_pairs_per_task,
            "skipped_identical_pairs": skipped_identical_pairs,
            "pairs": [
                {
                    "pair_id": pair["pair_id"],
                    "task": pair["task"],
                    "pair_path": str(pairs_dir / pair["pair_id"] / "pair.json"),
                }
                for pair in pairs
            ],
        }
        _write_json(config.output_dir / "manifest.json", manifest)
        _write_json(config.output_dir / "judge_manifest.json", {"pairs": judge_manifest})
        _write_json(config.output_dir / "pairs.json", {"pairs": pairs})
        _write_pairs_csv(config.output_dir / "pairs.csv", pairs)
        return manifest

    def _pair_record(
        self,
        pair_id: str,
        task: str,
        a: dict[str, Any],
        b: dict[str, Any],
        variant_a_path: Path,
        variant_b_path: Path,
    ) -> dict[str, Any]:
        deltas = _metric_deltas(a["metrics"], b["metrics"])
        return {
            "pair_id": pair_id,
            "task": task,
            "variant_a_id": a["variant_id"],
            "variant_b_id": b["variant_id"],
            "variant_a_path": str(variant_a_path),
            "variant_b_path": str(variant_b_path),
            "variant_a_source_path": a["final_path"],
            "variant_b_source_path": b["final_path"],
            "variant_a_metrics": a["metrics"],
            "variant_b_metrics": b["metrics"],
            "delta_b_minus_a": deltas,
        }


class HeuristicPreferenceJudge:
    @property
    def kind(self) -> str:
        return "heuristic_metric_proxy"

    def judge(self, pair: dict[str, Any]) -> dict[str, Any]:
        a_score = _proxy_score(pair["variant_a_metrics"])
        b_score = _proxy_score(pair["variant_b_metrics"])
        if abs(a_score - b_score) <= max(1.0, 0.02 * max(a_score, b_score)):
            preference = "tie"
        else:
            preference = "A" if a_score < b_score else "B"
        return {
            "pair_id": pair["pair_id"],
            "judge_kind": self.kind,
            "preference": preference,
            "confidence": 0.5,
            "rationale": (
                "Dry-run heuristic based on proof burden, SMT fragility, "
                "and verifier cost; not an independent label."
            ),
            "raw_text": "",
        }


class ClaudePreferenceJudge:
    def __init__(
        self,
        project_root: Path,
        *,
        model: str | None = None,
        timeout: int = 300,
    ) -> None:
        self.project_root = project_root
        self.model = model
        self.timeout = timeout

    @property
    def kind(self) -> str:
        return "claude_blind_preference"

    def judge(self, pair: dict[str, Any]) -> dict[str, Any]:
        variant_a = Path(pair["variant_a_path"]).read_text(encoding="utf-8")
        variant_b = Path(pair["variant_b_path"]).read_text(encoding="utf-8")
        prompt = _judge_prompt(variant_a, variant_b)
        agent = AgentFactory.create(AgentType.CLAUDE_CODE, model=self.model)

        with tempfile.TemporaryDirectory(prefix="proofgauge-verus-rq2-judge-") as tmp:
            workdir = Path(tmp)
            stream_path = workdir / "judge.stream.jsonl"
            exit_code = agent.run(
                prompt=prompt,
                workdir=str(workdir),
                output_path=str(stream_path),
                timeout=self.timeout,
            )
            raw_text = _extract_stream_text(stream_path)

        parsed = _parse_judge_json(raw_text)
        return {
            "pair_id": pair["pair_id"],
            "judge_kind": self.kind,
            "preference": parsed.get("preference", "unclear"),
            "confidence": parsed.get("confidence"),
            "rationale": parsed.get("rationale", ""),
            "raw_text": raw_text,
            "agent_exit_code": exit_code,
        }


class RQ2JudgeRunner:
    def run(
        self,
        pairs_dir: Path,
        output_dir: Path,
        judge: PreferenceJudge,
        *,
        limit: int | None = None,
        parallel: int = 1,
    ) -> dict[str, Any]:
        pairs = _load_pairs(pairs_dir)
        if limit is not None:
            pairs = pairs[:limit]
        output_dir.mkdir(parents=True, exist_ok=True)
        judgments = _parallel_map_ordered(pairs, judge.judge, parallel)
        summary = {
            "judge_kind": judge.kind,
            "pair_count": len(judgments),
            "parallel": max(1, parallel),
            "preference_counts": _counts(j.get("preference") for j in judgments),
        }
        _write_json(output_dir / "judgments.json", {"judgments": judgments, "summary": summary})
        _write_judgments_csv(output_dir / "judgments.csv", judgments)
        return summary


class RQ2StabilityRunner:
    def __init__(self, verus_runner: VerusRunner):
        self.verus_runner = verus_runner

    def run(
        self,
        pairs_dir: Path,
        output_dir: Path,
        *,
        repeats: int = 3,
        timeout: int | None = None,
        limit: int | None = None,
        parallel: int = 1,
    ) -> dict[str, Any]:
        pairs = _load_pairs(pairs_dir)
        if limit is not None:
            pairs = pairs[:limit]
        output_dir.mkdir(parents=True, exist_ok=True)

        jobs = [(pair, side) for pair in pairs for side in ("a", "b")]

        def run_job(job: tuple[dict[str, Any], str]) -> dict[str, Any]:
            pair, side = job
            path = Path(pair[f"variant_{side}_path"])
            runs = [
                self.verus_runner.verify(str(path), timeout=timeout).to_dict()
                for _ in range(repeats)
            ]
            return {
                "pair_id": pair["pair_id"],
                "task": pair["task"],
                "variant": side.upper(),
                "path": str(path),
                "runs": runs,
                "summary": _stability_summary(runs),
            }

        records = _parallel_map_ordered(jobs, run_job, parallel)

        summary = {
            "record_count": len(records),
            "pair_count": len({record["pair_id"] for record in records}),
            "repeats": repeats,
            "parallel": max(1, parallel),
        }
        _write_json(output_dir / "stability.json", {"records": records, "summary": summary})
        _write_stability_csv(output_dir / "stability.csv", records)
        return summary


class RQ2RepairRunner:
    def __init__(self, project_root: Path):
        self.project_root = project_root

    def run(
        self,
        pairs_dir: Path,
        output_dir: Path,
        *,
        agent_type: str = AgentType.CLAUDE_CODE.value,
        model: str | None = None,
        verus_path: str | None = None,
        task_timeout: int = 300,
        limit: int | None = None,
    ) -> dict[str, Any]:
        pairs = _load_pairs(pairs_dir)
        if limit is not None:
            pairs = pairs[:limit]
        output_dir.mkdir(parents=True, exist_ok=True)
        for pattern in (
            "*.result.json",
            "*.final.rs",
            "*.stream.jsonl",
            "*.stream.txt",
            "*.stderr.txt",
        ):
            for stale in output_dir.glob(pattern):
                stale.unlink()

        tasks_dir = output_dir / "perturbed_tasks"
        if tasks_dir.exists():
            shutil.rmtree(tasks_dir)
        tasks_dir.mkdir(parents=True)

        task_records: list[dict[str, Any]] = []
        for pair in pairs:
            for side in ("a", "b"):
                source = Path(pair[f"variant_{side}_path"])
                task_name = _safe_id(f"{pair['pair_id']}__variant_{side}")
                target = tasks_dir / f"{task_name}.rs"
                perturbed, perturbation = _apply_repair_perturbation(
                    source.read_text(encoding="utf-8")
                )
                target.write_text(perturbed, encoding="utf-8")
                task_records.append({
                    "pair_id": pair["pair_id"],
                    "task": pair["task"],
                    "variant": side.upper(),
                    "task_name": task_name,
                    "task_path": str(target),
                    "perturbation": perturbation,
                })

        agent = AgentFactory.create(agent_type, model=model)
        resolved_verus_path = VerusRunner(verus_path=verus_path).find_verus(
            str(self.project_root)
        )
        runner = TaskRunner(
            agent=agent,
            extractor=VerificationExtractor(VerusRunner(verus_path=resolved_verus_path)),
            workspace_manager=WorkspaceManager(self.project_root),
            verus_path=resolved_verus_path,
        )

        repair_results: list[dict[str, Any]] = []
        prompt = _repair_prompt(runner.verus_path)
        for record in task_records:
            result = runner.run(
                task_file=record["task_path"],
                output_dir=output_dir,
                skills_config="none",
                task_timeout=task_timeout,
                custom_prompt=prompt,
            )
            repair_results.append({**record, "result": result})

        summary = {
            "repair_attempts": len(repair_results),
            "verified": sum(1 for item in repair_results if item["result"].get("verified")),
            "verified_rate": (
                sum(1 for item in repair_results if item["result"].get("verified"))
                / len(repair_results)
                if repair_results else 0
            ),
        }
        _write_json(output_dir / "repair_results.json", {
            "results": repair_results,
            "summary": summary,
        })
        _write_repair_csv(output_dir / "repair_results.csv", repair_results)
        return summary


class RQ2CorrelationAnalyzer:
    def analyze(
        self,
        pairs_dir: Path,
        output_dir: Path,
        *,
        judgments_path: Path | None = None,
        stability_path: Path | None = None,
        repair_path: Path | None = None,
    ) -> dict[str, Any]:
        pairs = _load_pairs(pairs_dir)
        output_dir.mkdir(parents=True, exist_ok=True)

        analysis: dict[str, Any] = {
            "pair_count": len(pairs),
            "preference": None,
            "stability": None,
            "repair": None,
        }
        if judgments_path and judgments_path.is_file():
            analysis["preference"] = self._analyze_preference(pairs, judgments_path)
        if stability_path and stability_path.is_file():
            analysis["stability"] = self._analyze_stability(pairs, stability_path)
        if repair_path and repair_path.is_file():
            analysis["repair"] = self._analyze_repair(pairs, repair_path)

        _write_json(output_dir / "rq2_analysis.json", analysis)
        return analysis

    def _analyze_preference(
        self,
        pairs: list[dict[str, Any]],
        judgments_path: Path,
    ) -> dict[str, Any]:
        by_pair = {pair["pair_id"]: pair for pair in pairs}
        judgments = _read_json(judgments_path).get("judgments", [])
        outcomes: dict[str, str] = {}
        for judgment in judgments:
            preference = judgment.get("preference")
            if preference not in {"A", "B"}:
                continue
            pair = by_pair.get(judgment.get("pair_id"))
            if not pair:
                continue
            outcomes[pair["pair_id"]] = preference

        return {
            "labeled_pairs": len(outcomes),
            "metrics": _metric_prediction_results(pairs, outcomes),
            "families": _family_prediction_results(pairs, outcomes),
        }

    def _analyze_stability(
        self,
        pairs: list[dict[str, Any]],
        stability_path: Path,
    ) -> dict[str, Any]:
        _ = pairs
        records = _read_json(stability_path).get("records", [])
        outcomes = _stability_outcomes(records)
        return {
            "records": len(records),
            "mean_pass_rate": _mean([
                record["summary"].get("pass_rate", 0)
                for record in records
                if isinstance(record.get("summary"), dict)
            ]),
            "labeled_pairs": len(outcomes),
            "metrics": _metric_prediction_results(pairs, outcomes),
            "families": _family_prediction_results(pairs, outcomes),
        }

    def _analyze_repair(self, pairs: list[dict[str, Any]], repair_path: Path) -> dict[str, Any]:
        _ = pairs
        results = _read_json(repair_path).get("results", [])
        outcomes = _repair_outcomes(results)
        return {
            "repair_attempts": len(results),
            "verified_rate": (
                sum(1 for item in results if item.get("result", {}).get("verified"))
                / len(results)
                if results else 0
            ),
            "labeled_pairs": len(outcomes),
            "metrics": _metric_prediction_results(pairs, outcomes),
            "families": _family_prediction_results(pairs, outcomes),
        }


def _variant_id(result_dir: Path, task: str) -> str:
    return _safe_id(f"{result_dir.name}__{task}")


def select_candidate_completion_tasks(
    *,
    variants_path: Path,
    dataset_manifest_path: Path,
    max_tasks: int = 8,
    min_unique_verified: int = 2,
    max_candidate_attempts: int | None = None,
) -> list[dict[str, Any]]:
    variants_payload = _read_json(variants_path)
    attempt_counts: dict[str, int] = {}
    for variant in variants_payload.get("variants", []):
        task = str(variant.get("task") or "")
        attempt_counts[task] = attempt_counts.get(task, 0) + 1
    unique_verified: dict[str, set[str]] = {}
    verified_counts: dict[str, int] = {}
    for variant in variants_payload.get("variants", []):
        if not variant.get("verified"):
            continue
        task = str(variant.get("task") or "")
        final_path = Path(str(variant.get("final_path") or ""))
        if not task or not final_path.is_file():
            continue
        verified_counts[task] = verified_counts.get(task, 0) + 1
        unique_verified.setdefault(task, set()).add(_normalized_proof_hash(final_path.read_text()))

    manifest = _read_json(dataset_manifest_path)
    candidates: list[dict[str, Any]] = []
    for task_info in manifest.get("tasks", []):
        benchmark_file = str(task_info.get("benchmark_file") or "")
        if not benchmark_file:
            continue
        task = benchmark_file.removesuffix(".rs")
        if max_candidate_attempts is not None and attempt_counts.get(task, 0) >= max_candidate_attempts:
            continue
        unique_count = len(unique_verified.get(task, set()))
        if unique_count >= min_unique_verified:
            continue

        metrics = task_info.get("ground_truth_metrics", {})
        if not isinstance(metrics, dict):
            metrics = {}
        proof_burden = _number(metrics.get("proof_burden_score")) or 0
        smt_fragility = _number(metrics.get("smt_fragility_score")) or 0
        proof_lines = _number(metrics.get("proof_lines")) or 0
        score = proof_burden + smt_fragility + 0.1 * proof_lines
        candidates.append({
            "task": task,
            "verified_count": verified_counts.get(task, 0),
            "unique_verified_count": unique_count,
            "proof_burden_score": proof_burden,
            "smt_fragility_score": smt_fragility,
            "proof_lines": proof_lines,
            "score": score,
        })

    candidates.sort(
        key=lambda item: (
            float(item["score"]),
            -float(item["unique_verified_count"]),
            -float(item["verified_count"]),
            str(item["task"]),
        ),
        reverse=True,
    )
    return candidates[:max_tasks]


def _safe_id(value: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_.-]+", "_", value).strip("_")
    if len(cleaned) <= 180:
        return cleaned
    digest = hashlib.sha1(cleaned.encode("utf-8")).hexdigest()[:10]
    return f"{cleaned[:169]}_{digest}"


def _stable_bool(value: str) -> bool:
    return sum(value.encode("utf-8")) % 2 == 0


def _read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _unique_existing_paths(paths: list[str]) -> list[str]:
    unique_paths: list[str] = []
    seen: set[str] = set()
    for path in paths:
        resolved = str(Path(path).resolve())
        if resolved in seen or not Path(path).is_dir():
            continue
        seen.add(resolved)
        unique_paths.append(path)
    return unique_paths


def _parallel_map_ordered(
    items: list[Any],
    worker: Any,
    parallel: int,
) -> list[Any]:
    workers = max(1, int(parallel or 1))
    if workers == 1 or len(items) <= 1:
        return [worker(item) for item in items]

    results: list[Any] = [None] * len(items)
    with ThreadPoolExecutor(max_workers=workers) as executor:
        future_to_index = {
            executor.submit(worker, item): index for index, item in enumerate(items)
        }
        for future in as_completed(future_to_index):
            results[future_to_index[future]] = future.result()
    return results


def _write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2), encoding="utf-8")


def _metric_deltas(a: dict[str, Any], b: dict[str, Any]) -> dict[str, float]:
    deltas: dict[str, float] = {}
    for metric in RQ_METRICS:
        av = a.get(metric)
        bv = b.get(metric)
        if isinstance(av, int | float) and isinstance(bv, int | float):
            deltas[metric] = bv - av
    return deltas


def _stats(values: list[int | float]) -> dict[str, float]:
    sorted_values = sorted(float(v) for v in values)
    n = len(sorted_values)
    mean = sum(sorted_values) / n
    variance = sum((value - mean) ** 2 for value in sorted_values) / n
    return {
        "n": n,
        "min": sorted_values[0],
        "max": sorted_values[-1],
        "range": sorted_values[-1] - sorted_values[0],
        "mean": mean,
        "std": math.sqrt(variance),
    }


def _mean(values: list[int | float]) -> float:
    return sum(values) / len(values) if values else 0.0


def _counts(values: Any) -> dict[str, int]:
    counts: dict[str, int] = {}
    for value in values:
        key = str(value)
        counts[key] = counts.get(key, 0) + 1
    return counts


def _proxy_score(metrics: dict[str, Any]) -> float:
    return (
        float(metrics.get("proof_burden_score") or 0)
        + float(metrics.get("smt_fragility_score") or 0)
        + 0.0001 * float(metrics.get("rlimit_count") or 0)
        + 0.01 * float(metrics.get("smt_time_ms") or 0)
    )


def _metric_prediction_results(
    pairs: list[dict[str, Any]],
    outcomes: dict[str, str],
) -> dict[str, dict[str, float | int]]:
    results: dict[str, dict[str, float | int]] = {}
    for metric in RQ_METRICS:
        correct = 0
        total = 0
        for pair in pairs:
            preference = outcomes.get(pair.get("pair_id"))
            if preference not in {"A", "B"}:
                continue
            delta = pair.get("delta_b_minus_a", {}).get(metric)
            if not isinstance(delta, int | float) or delta == 0:
                continue
            predicted = "B" if delta < 0 else "A"
            total += 1
            if predicted == preference:
                correct += 1
        if total:
            results[metric] = {
                "n": total,
                "accuracy": correct / total,
                "correct": correct,
            }
    return results


def _family_prediction_results(
    pairs: list[dict[str, Any]],
    outcomes: dict[str, str],
) -> dict[str, dict[str, float | int]]:
    results: dict[str, dict[str, float | int]] = {}
    for family, metrics in RQ_METRIC_FAMILIES.items():
        correct = 0
        total = 0
        for pair in pairs:
            preference = outcomes.get(pair.get("pair_id"))
            if preference not in {"A", "B"}:
                continue
            a_score = _family_score(pair.get("variant_a_metrics", {}), metrics)
            b_score = _family_score(pair.get("variant_b_metrics", {}), metrics)
            if a_score is None or b_score is None or a_score == b_score:
                continue
            predicted = "A" if a_score < b_score else "B"
            total += 1
            if predicted == preference:
                correct += 1
        if total:
            results[family] = {
                "n": total,
                "accuracy": correct / total,
                "correct": correct,
            }
    return results


def _family_score(metrics: dict[str, Any], keys: list[str]) -> float | None:
    values = [
        float(metrics[key])
        for key in keys
        if isinstance(metrics.get(key), int | float)
    ]
    return sum(values) if values else None


def _stability_outcomes(records: list[dict[str, Any]]) -> dict[str, str]:
    by_pair: dict[str, dict[str, dict[str, Any]]] = {}
    for record in records:
        pair_id = str(record.get("pair_id", ""))
        variant = str(record.get("variant", "")).upper()
        if variant not in {"A", "B"}:
            continue
        by_pair.setdefault(pair_id, {})[variant] = record

    outcomes: dict[str, str] = {}
    for pair_id, sides in by_pair.items():
        a = sides.get("A")
        b = sides.get("B")
        if not a or not b:
            continue
        preference = _compare_stability_records(a, b)
        if preference in {"A", "B"}:
            outcomes[pair_id] = preference
    return outcomes


def _compare_stability_records(a: dict[str, Any], b: dict[str, Any]) -> str | None:
    a_summary = a.get("summary", {})
    b_summary = b.get("summary", {})
    if not isinstance(a_summary, dict) or not isinstance(b_summary, dict):
        return None

    a_pass = _number(a_summary.get("pass_rate"))
    b_pass = _number(b_summary.get("pass_rate"))
    if a_pass is not None and b_pass is not None and a_pass != b_pass:
        return "A" if a_pass > b_pass else "B"

    for key in ("total_time_ms", "smt_time_ms", "rlimit_count"):
        a_mean = _nested_number(a_summary, key, "mean")
        b_mean = _nested_number(b_summary, key, "mean")
        if a_mean is not None and b_mean is not None and a_mean != b_mean:
            return "A" if a_mean < b_mean else "B"
    return None


def _repair_outcomes(results: list[dict[str, Any]]) -> dict[str, str]:
    if any("event_id" in item for item in results):
        return _event_repair_outcomes(results)

    by_pair: dict[str, dict[str, dict[str, Any]]] = {}
    for item in results:
        pair_id = str(item.get("pair_id", ""))
        variant = str(item.get("variant", "")).upper()
        if variant not in {"A", "B"}:
            continue
        by_pair.setdefault(pair_id, {})[variant] = item

    outcomes: dict[str, str] = {}
    for pair_id, sides in by_pair.items():
        a = sides.get("A")
        b = sides.get("B")
        if not a or not b:
            continue
        preference = _compare_repair_records(a, b)
        if preference in {"A", "B"}:
            outcomes[pair_id] = preference
    return outcomes


def _event_repair_outcomes(results: list[dict[str, Any]]) -> dict[str, str]:
    by_pair_event: dict[str, dict[str, dict[str, dict[str, Any]]]] = {}
    for item in results:
        pair_id = str(item.get("pair_id", ""))
        event_id = str(item.get("event_id", ""))
        variant = str(item.get("variant", "")).upper()
        if not pair_id or not event_id or variant not in {"A", "B"}:
            continue
        by_pair_event.setdefault(pair_id, {}).setdefault(event_id, {})[variant] = item

    outcomes: dict[str, str] = {}
    for pair_id, events in by_pair_event.items():
        aggregate = {
            "A": {"successes": 0, "effort": 0.0, "effort_n": 0},
            "B": {"successes": 0, "effort": 0.0, "effort_n": 0},
        }
        compared_events = 0
        for sides in events.values():
            a = sides.get("A")
            b = sides.get("B")
            if not a or not b:
                continue
            compared_events += 1
            for label, item in (("A", a), ("B", b)):
                result = item.get("result", {})
                if isinstance(result, dict) and _repair_success(result):
                    aggregate[label]["successes"] += 1
                    effort = _repair_effort(result)
                    if effort is not None:
                        aggregate[label]["effort"] += effort
                        aggregate[label]["effort_n"] += 1

        if compared_events == 0:
            continue
        a_success = aggregate["A"]["successes"]
        b_success = aggregate["B"]["successes"]
        if a_success != b_success:
            outcomes[pair_id] = "A" if a_success > b_success else "B"
            continue

        a_mean = _safe_mean_effort(aggregate["A"])
        b_mean = _safe_mean_effort(aggregate["B"])
        if a_mean is not None and b_mean is not None and a_mean != b_mean:
            outcomes[pair_id] = "A" if a_mean < b_mean else "B"
    return outcomes


def _compare_repair_records(a: dict[str, Any], b: dict[str, Any]) -> str | None:
    a_result = a.get("result", {})
    b_result = b.get("result", {})
    if not isinstance(a_result, dict) or not isinstance(b_result, dict):
        return None

    a_verified = _repair_success(a_result)
    b_verified = _repair_success(b_result)
    if a_verified != b_verified:
        return "A" if a_verified else "B"
    if not a_verified and not b_verified:
        return None

    a_effort = _repair_effort(a_result)
    b_effort = _repair_effort(b_result)
    if a_effort is None or b_effort is None or a_effort == b_effort:
        return None
    return "A" if a_effort < b_effort else "B"


def _repair_effort(result: dict[str, Any]) -> float | None:
    explicit = _number(result.get("repair_effort_score"))
    if explicit is not None:
        return explicit
    total_time = _number(result.get("total_time_seconds"))
    turns = _number(result.get("total_turns")) or 0
    tokens = _number(result.get("total_tokens")) or 0
    if total_time is None:
        return None
    proof_diff = _number(result.get("proof_diff_lines")) or 0
    smt_time = _number(result.get("smt_time_ms")) or 0
    return total_time + 30.0 * turns + 0.0001 * tokens + 0.05 * proof_diff + 0.001 * smt_time


def _repair_success(result: dict[str, Any]) -> bool:
    if not isinstance(result, dict) or not result.get("verified"):
        return False
    audit = result.get("consistency_audit")
    if not isinstance(audit, dict):
        return True
    return bool(audit.get("passed"))


def _safe_mean_effort(summary: dict[str, float | int]) -> float | None:
    n = summary.get("effort_n")
    effort = summary.get("effort")
    if not isinstance(n, int | float) or not isinstance(effort, int | float) or n <= 0:
        return None
    return float(effort) / float(n)


def _number(value: Any) -> float | None:
    return float(value) if isinstance(value, int | float) else None


def _nested_number(data: dict[str, Any], key: str, nested_key: str) -> float | None:
    nested = data.get(key)
    if not isinstance(nested, dict):
        return None
    return _number(nested.get(nested_key))


def _load_pairs(pairs_dir: Path) -> list[dict[str, Any]]:
    source = pairs_dir / "pairs.json"
    if source.is_file():
        return list(_read_json(source).get("pairs", []))
    return [
        _read_json(path)
        for path in sorted((pairs_dir / "pairs").glob("*/pair.json"))
    ]


def _extract_stream_text(stream_path: Path) -> str:
    chunks: list[str] = []
    if not stream_path.is_file():
        return ""
    for line in stream_path.read_text(encoding="utf-8").splitlines():
        try:
            entry = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(entry.get("text"), str):
            chunks.append(entry["text"])
        message = entry.get("message")
        if isinstance(message, dict):
            for part in message.get("content", []) or []:
                if isinstance(part, dict) and isinstance(part.get("text"), str):
                    chunks.append(part["text"])
        content = entry.get("content")
        if isinstance(content, list):
            for part in content:
                if isinstance(part, dict) and isinstance(part.get("text"), str):
                    chunks.append(part["text"])
        elif isinstance(content, str):
            chunks.append(content)
    return "\n".join(chunks)


def _parse_judge_json(raw_text: str) -> dict[str, Any]:
    match = re.search(r"\{.*\}", raw_text, flags=re.DOTALL)
    if not match:
        return {"preference": "unclear", "rationale": raw_text[:1000]}
    try:
        data = json.loads(match.group(0))
    except json.JSONDecodeError:
        return {"preference": "unclear", "rationale": raw_text[:1000]}
    preference = str(data.get("preference", "unclear")).upper()
    if preference not in {"A", "B", "TIE", "UNCLEAR"}:
        preference = "unclear"
    elif preference in {"TIE", "UNCLEAR"}:
        preference = preference.lower()
    return {
        "preference": preference,
        "confidence": data.get("confidence"),
        "rationale": data.get("rationale", ""),
    }


def _judge_prompt(variant_a: str, variant_b: str) -> str:
    return f"""You are judging two verified Verus proofs for the same task.
Do not prefer a proof solely because it is shorter. Judge maintainability:
understandability, locality, lack of redundant proof scaffolding, lower
SMT-fragility, and likely ease of repair after small changes.

Return only JSON:
{{
  "preference": "A" | "B" | "tie" | "unclear",
  "confidence": 0.0,
  "rationale": "short reason"
}}

Variant A:
```rust
{variant_a}
```

Variant B:
```rust
{variant_b}
```
"""


def _repair_prompt(verus_path: str) -> str:
    base = PromptBuilder.verification_prompt(verus_path, skills_config="none")
    return (
        base
        + "\n\nThis file may contain a small controlled perturbation inserted for "
        "a maintainability repair-cost experiment. Repair the proof so the file "
        "verifies again. Do not use assume() or admit()."
    )


def _apply_repair_perturbation(content: str) -> tuple[str, str]:
    lines = content.splitlines()
    for index, line in enumerate(lines):
        stripped = line.strip()
        if stripped.startswith("assert") and stripped.endswith(";"):
            del lines[index]
            return "\n".join(lines) + "\n", "delete_single_line_assert"

    marker = "verus! {"
    injection = (
        "\nproof fn rq2_controlled_repair_obligation() {\n"
        "    assert(false);\n"
        "}\n"
    )
    if marker in content:
        return (
            content.replace(marker, marker + injection, 1),
            "insert_false_proof_obligation",
        )
    return (
        content + "\nverus! {" + injection + "}\n",
        "insert_false_proof_obligation",
    )


def _stability_summary(runs: list[dict[str, Any]]) -> dict[str, Any]:
    pass_count = sum(1 for run in runs if run.get("verified"))
    total_times = [
        run.get("timing", {}).get("total_ms", 0)
        for run in runs
        if isinstance(run.get("timing"), dict)
    ]
    smt_times = [
        run.get("timing", {}).get("smt_run_ms", 0)
        for run in runs
        if isinstance(run.get("timing"), dict)
    ]
    rlimits = [
        run.get("timing", {}).get("rlimit_count", 0)
        for run in runs
        if isinstance(run.get("timing"), dict)
    ]
    return {
        "runs": len(runs),
        "pass_rate": pass_count / len(runs) if runs else 0,
        "total_time_ms": _stats(total_times) if total_times else {},
        "smt_time_ms": _stats(smt_times) if smt_times else {},
        "rlimit_count": _stats(rlimits) if rlimits else {},
    }


def _write_variant_csv(path: Path, variants: list[dict[str, Any]]) -> None:
    columns = [
        "variant_id",
        "task",
        "verified",
        "source_result_dir",
        "final_path",
        *RQ_METRICS,
    ]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for item in variants:
            row = {
                "variant_id": item["variant_id"],
                "task": item["task"],
                "verified": item["verified"],
                "source_result_dir": item["source_result_dir"],
                "final_path": item["final_path"],
            }
            for metric in RQ_METRICS:
                row[metric] = item["metrics"].get(metric)
            writer.writerow(row)


def _write_pairs_csv(path: Path, pairs: list[dict[str, Any]]) -> None:
    columns = ["pair_id", "task", "variant_a_id", "variant_b_id"] + [
        f"delta_{metric}" for metric in RQ_METRICS
    ]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for pair in pairs:
            row = {
                "pair_id": pair["pair_id"],
                "task": pair["task"],
                "variant_a_id": pair["variant_a_id"],
                "variant_b_id": pair["variant_b_id"],
            }
            for metric in RQ_METRICS:
                row[f"delta_{metric}"] = pair["delta_b_minus_a"].get(metric)
            writer.writerow(row)


def _write_judgments_csv(path: Path, judgments: list[dict[str, Any]]) -> None:
    columns = ["pair_id", "judge_kind", "preference", "confidence", "rationale"]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for judgment in judgments:
            writer.writerow({key: judgment.get(key) for key in columns})


def _write_stability_csv(path: Path, records: list[dict[str, Any]]) -> None:
    columns = ["pair_id", "task", "variant", "path", "pass_rate", "runs"]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for record in records:
            writer.writerow({
                "pair_id": record["pair_id"],
                "task": record["task"],
                "variant": record["variant"],
                "path": record["path"],
                "pass_rate": record["summary"].get("pass_rate"),
                "runs": record["summary"].get("runs"),
            })


def _write_repair_csv(path: Path, results: list[dict[str, Any]]) -> None:
    columns = [
        "pair_id",
        "task",
        "variant",
        "task_name",
        "perturbation",
        "verified",
        "total_time_seconds",
        "cost_usd",
        "total_turns",
        "verification_time_ms",
        "smt_time_ms",
        "rlimit_count",
    ]
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns)
        writer.writeheader()
        for item in results:
            result = item.get("result", {})
            writer.writerow({
                "pair_id": item["pair_id"],
                "task": item["task"],
                "variant": item["variant"],
                "task_name": item["task_name"],
                "perturbation": item.get("perturbation"),
                "verified": result.get("verified"),
                "total_time_seconds": result.get("total_time_seconds"),
                "cost_usd": result.get("cost_usd"),
                "total_turns": result.get("total_turns"),
                "verification_time_ms": result.get("verification_time_ms"),
                "smt_time_ms": result.get("smt_time_ms"),
                "rlimit_count": result.get("rlimit_count"),
            })


def _path_for_config(path: Path, project_root: Path) -> Path:
    resolved_path = path.resolve()
    resolved_root = project_root.resolve()
    try:
        return resolved_path.relative_to(resolved_root)
    except ValueError:
        return resolved_path
