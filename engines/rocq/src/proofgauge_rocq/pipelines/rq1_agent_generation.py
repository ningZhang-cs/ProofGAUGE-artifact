from __future__ import annotations

import csv
import shutil
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from proofgauge_rocq.agents.base import AgentRunResult
from proofgauge_rocq.agents.factory import create_agent
from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics
from proofgauge_rocq.analysis.safety import find_unsound_escapes, normalize_statement
from proofgauge_rocq.core.json_io import write_json
from proofgauge_rocq.core.models import AgentTaskSpec, PipelineConfig, VariantResult, VerificationRecord
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor
from proofgauge_rocq.runners.verifier import RocqVerifier, copy_coq_dependency


class RQ1AgentGenerationPipeline:
    def __init__(self, config: PipelineConfig):
        self._config = config
        self._agent = create_agent(config.agent)
        self._extractor = TheoremBlockExtractor()

    def run(
        self,
        output_dir: Path,
        *,
        samples: int,
        max_workers: int = 1,
        resume_existing: bool = False,
    ) -> list[VariantResult]:
        output_dir.mkdir(parents=True, exist_ok=True)
        jobs = [
            (job_index, task, sample_index)
            for job_index, (task, sample_index) in enumerate(
                (task, sample_index)
                for task in self._config.agent_tasks
                for sample_index in range(samples)
            )
        ]
        completed: list[tuple[int, VariantResult, dict[str, object]]] = []
        if max_workers <= 1:
            for job_index, task, sample_index in jobs:
                result, agent_run = self._run_sample(
                    output_dir,
                    task,
                    sample_index,
                    resume_existing=resume_existing,
                )
                completed.append((job_index, result, agent_run.to_dict()))
        else:
            with ThreadPoolExecutor(max_workers=max_workers) as executor:
                futures = {
                    executor.submit(
                        self._run_sample,
                        output_dir,
                        task,
                        sample_index,
                        resume_existing=resume_existing,
                    ): job_index
                    for job_index, task, sample_index in jobs
                }
                for future in as_completed(futures):
                    job_index = futures[future]
                    result, agent_run = future.result()
                    completed.append((job_index, result, agent_run.to_dict()))

        completed.sort(key=lambda item: item[0])
        results = [item[1] for item in completed]
        agent_runs = [item[2] for item in completed]
        write_json(
            output_dir / "agent_variants.json",
            {
                "dataset_id": self._config.dataset_id,
                "samples": samples,
                "max_workers": max_workers,
                "agent": self._config.agent.__dict__,
                "variants": [result.to_dict() for result in results],
                "agent_runs": agent_runs,
            },
        )
        self._write_csv(output_dir / "agent_variants.csv", results)
        self._write_report(output_dir / "agent_variants.md", results)
        return results

    def _run_sample(
        self,
        output_dir: Path,
        task: AgentTaskSpec,
        sample_index: int,
        resume_existing: bool = False,
    ) -> tuple[VariantResult, AgentRunResult]:
        variant_id = f"agent_sample_{sample_index + 1:02d}"
        sample_dir = output_dir / "workspaces" / f"{task.task_id}__{variant_id}"
        variant_path = output_dir / "variants" / f"{task.task_id}__{variant_id}.v"
        if resume_existing and variant_path.is_file():
            return self._reuse_existing_sample(output_dir, task, sample_index)

        sample_dir.mkdir(parents=True, exist_ok=True)
        task_path = sample_dir / "task.v"
        shutil.copy2(task.path, task_path)
        self._copy_dependencies(sample_dir, task)
        project = self._trial_project(sample_dir, task)
        RocqVerifier(project).compile_dependencies()

        stream_ext = ".stream.jsonl" if self._agent_prefix() == "codex" else ".stream.txt"
        stream_path = sample_dir / f"{self._agent_prefix()}{stream_ext}"
        last_message_path = sample_dir / f"{self._agent_prefix()}.last.txt"
        agent_run = self._agent.run(
            prompt=self._proof_generation_prompt(task.theorem_name),
            workdir=sample_dir,
            stream_path=stream_path,
            last_message_path=last_message_path,
        )

        verifier = RocqVerifier(project)
        verifier.compile_dependencies()
        verification = verifier.verify_relative(Path("task.v"))
        final_content = task_path.read_text()
        proof_block = self._find_generated_block(final_content, task.theorem_name)
        verification = _reject_unsound_output(verification, proof_block)
        verification = _reject_statement_change(
            verification,
            before=self._find_generated_block(task.path.read_text(), task.theorem_name),
            after=proof_block,
        )
        metrics = count_rocq_metrics(final_content)
        variant_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(task_path, variant_path)

        return (
            VariantResult(
                task_id=task.task_id,
                variant_id=variant_id,
                theorem_name=task.theorem_name,
                path=str(variant_path),
                source=task.source,
                verifier=verification,
                metrics=metrics,
            ),
            agent_run,
        )

    def _reuse_existing_sample(
        self,
        output_dir: Path,
        task: AgentTaskSpec,
        sample_index: int,
    ) -> tuple[VariantResult, AgentRunResult]:
        variant_id = f"agent_sample_{sample_index + 1:02d}"
        variant_path = output_dir / "variants" / f"{task.task_id}__{variant_id}.v"
        sample_dir = output_dir / "workspaces" / f"{task.task_id}__{variant_id}"
        sample_dir.mkdir(parents=True, exist_ok=True)
        task_path = sample_dir / "task.v"
        if not task_path.is_file():
            shutil.copy2(variant_path, task_path)
            self._copy_dependencies(sample_dir, task)

        project = self._trial_project(sample_dir, task)
        verifier = RocqVerifier(project)
        verifier.compile_dependencies()
        verification = verifier.verify_relative(Path("task.v"))
        final_content = task_path.read_text()
        proof_block = self._find_generated_block(final_content, task.theorem_name)
        verification = _reject_unsound_output(verification, proof_block)
        verification = _reject_statement_change(
            verification,
            before=self._find_generated_block(task.path.read_text(), task.theorem_name),
            after=proof_block,
        )
        metrics = count_rocq_metrics(final_content)

        return (
            VariantResult(
                task_id=task.task_id,
                variant_id=variant_id,
                theorem_name=task.theorem_name,
                path=str(variant_path),
                source=task.source,
                verifier=verification,
                metrics=metrics,
            ),
            AgentRunResult(
                command=["resume-existing", str(variant_path)],
                exit_code=0,
                elapsed_seconds=0.0,
                stdout_path="",
                stderr_path="",
                last_message_path=str(sample_dir / f"{self._agent_prefix()}.last.txt"),
                tokens_used=0,
            ),
        )

    def _find_generated_block(self, content: str, theorem_name: str) -> str:
        try:
            return self._extractor.find(content, theorem_name).text
        except ValueError:
            return content

    def _copy_dependencies(self, sample_dir: Path, task: AgentTaskSpec) -> None:
        for dependency in self._compile_before(task):
            copy_coq_dependency(self._config.project.root, sample_dir, dependency)

    def _trial_project(self, sample_dir: Path, task: AgentTaskSpec):
        project = self._config.project
        return type(project)(
            root=sample_dir,
            coqc_args=project.coqc_args,
            compile_before=self._compile_before(task),
            timeout_seconds=project.timeout_seconds,
        )

    def _compile_before(self, task: AgentTaskSpec) -> list[Path]:
        return task.compile_before or self._config.project.compile_before

    def _proof_generation_prompt(self, theorem_name: str) -> str:
        coqc_args = " ".join(self._config.project.coqc_args)
        return f"""You are completing a Coq proof task.

Edit only `task.v`.
Use only files in the current workspace. Do not inspect parent directories,
source datasets, hidden oracle folders, or any reference solution.

Goal:
- Replace the admitted proof of `{theorem_name}` with a real Coq proof.
- Preserve the theorem statement exactly.
- Prefer editing only the proof block for `{theorem_name}`.
- Do not use `Admitted`, `admit`, `Axiom`, `Parameter`, `Abort`, or unsound shortcuts.
- Preserve imports, definitions, and all unrelated theorem statements.
- Verify with:
  opam exec --switch=coq-8.18 -- coqc {coqc_args} task.v

Stop after `task.v` verifies."""

    def _agent_prefix(self) -> str:
        agent_type = self._config.agent.type
        if agent_type in {"claude", "claude_code"}:
            return "claude"
        if agent_type in {"opencode", "open_code"}:
            return "opencode"
        return "codex"

    def _write_csv(self, path: Path, results: list[VariantResult]) -> None:
        metric_names = sorted(results[0].metrics.keys()) if results else []
        fieldnames = [
            "task_id",
            "variant_id",
            "theorem_name",
            "path",
            "coqc_success",
            "elapsed_seconds",
            *metric_names,
        ]
        with path.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=fieldnames)
            writer.writeheader()
            for result in results:
                row = {
                    "task_id": result.task_id,
                    "variant_id": result.variant_id,
                    "theorem_name": result.theorem_name,
                    "path": result.path,
                    "coqc_success": result.verifier.success,
                    "elapsed_seconds": result.verifier.elapsed_seconds,
                }
                row.update(result.metrics)
                writer.writerow(row)

    def _write_report(self, path: Path, results: list[VariantResult]) -> None:
        lines = [
            "# Rocq RQ1 Agent Variants\n",
            "\n",
            f"- dataset: `{self._config.dataset_id}`\n",
            f"- variants: {len(results)}\n",
            "\n",
            "| task | variant | coqc | proof lines | tactics | automation | scaffold | opacity |\n",
            "|---|---|---:|---:|---:|---:|---:|---:|\n",
        ]
        for result in results:
            coqc = "pass" if result.verifier.success else "fail"
            lines.append(
                "| {task} | {variant} | {coqc} | {proof_lines} | {tactics} | {automation} | {scaffold} | {opacity} |\n".format(
                    task=result.task_id,
                    variant=result.variant_id,
                    coqc=coqc,
                    proof_lines=result.metrics["proof_lines"],
                    tactics=result.metrics["tactic_step_count"],
                    automation=result.metrics["automation_tactic_count"],
                    scaffold=result.metrics["structural_scaffold_score"],
                    opacity=result.metrics["automation_opacity_score"],
                )
            )
        path.write_text("".join(lines))


def _reject_unsound_output(verification: VerificationRecord, content: str) -> VerificationRecord:
    escapes = find_unsound_escapes(content)
    if not escapes:
        return verification
    return VerificationRecord(
        target=verification.target,
        success=False,
        elapsed_seconds=verification.elapsed_seconds,
        command=verification.command,
        stderr=(
            verification.stderr
            + "\nRejected generated proof because it contains disallowed Coq escapes: "
            + ", ".join(sorted(set(escapes)))
        ).strip(),
    )


def _reject_statement_change(
    verification: VerificationRecord,
    *,
    before: str,
    after: str,
) -> VerificationRecord:
    before_statement = _statement_from_block(before)
    after_statement = _statement_from_block(after)
    if normalize_statement(before_statement) == normalize_statement(after_statement):
        return verification
    return VerificationRecord(
        target=verification.target,
        success=False,
        elapsed_seconds=verification.elapsed_seconds,
        command=verification.command,
        stderr=(
            verification.stderr
            + "\nRejected generated proof because it changed the target theorem statement."
        ).strip(),
    )


def _statement_from_block(block: str) -> str:
    lines = []
    for line in block.splitlines():
        lines.append(line)
        if line.rstrip().endswith("."):
            break
    return "\n".join(lines)
