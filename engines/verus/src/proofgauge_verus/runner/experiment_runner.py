from __future__ import annotations

import json
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Callable

from proofgauge_verus.agents.factory import AgentFactory
from proofgauge_verus.collectors.factory import CollectorFactory
from proofgauge_verus.core.config import ExperimentConfig
from proofgauge_verus.core.protocols import CLIAgent, ResultCollector, ResultExtractor
from proofgauge_verus.extractors.factory import ExtractorFactory
from proofgauge_verus.analysis.verus_runner import VerusRunner
from proofgauge_verus.runner.task_runner import TaskRunner
from proofgauge_verus.runner.workspace import WorkspaceManager


class ExperimentRunner:
    def __init__(
        self,
        agent: CLIAgent,
        extractor: ResultExtractor,
        collector: ResultCollector,
        config: ExperimentConfig,
    ):
        self.agent = agent
        self.extractor = extractor
        self.collector = collector
        self.config = config

    @classmethod
    def from_config(
        cls, config: ExperimentConfig, project_root: str | Path
    ) -> ExperimentRunner:
        project_root = Path(project_root)

        agent = AgentFactory.create(
            config.agent.type,
            model=config.agent.model,
            reasoning_effort=config.agent.reasoning_effort,
        )

        verus_runner = VerusRunner(
            verus_path=config.verus.path,
            timeout=config.verus.timeout_seconds,
        )
        try:
            verus_runner.find_verus(search_root=str(project_root))
        except Exception:
            pass

        extractor = ExtractorFactory.create(
            config.experiment_type,
            verus_runner=verus_runner,
        )

        collector = CollectorFactory.create(config.experiment_type)


        return cls(
            agent=agent,
            extractor=extractor,
            collector=collector,
            config=config,
        )

    def _run_single_task(
        self,
        task_file: Path,
        output_dir: Path,
        verus_path: str,
        project_root: Path,
    ) -> tuple[str, str, dict[str, Any]]:
        task_name = task_file.stem

        workspace_mgr = WorkspaceManager(project_root)
        task_runner = TaskRunner(
            agent=self.agent,
            extractor=self.extractor,
            workspace_manager=workspace_mgr,
            verus_path=verus_path,
        )

        try:
            result = task_runner.run(
                task_file=task_file,
                output_dir=output_dir,
                skills_config=str(self.config.skills_config),
                task_timeout=self.config.task_timeout_seconds,
                custom_prompt=self.config.custom_prompt,
            )
            if self.config.is_proof_maintenance:
                status = (
                    "IMPROVED"
                    if result.get("accepted_improvement", False)
                    else "VERIFIED_NO_IMPROVEMENT"
                    if result.get("verified", False)
                    else "FAILED"
                )
            else:
                verified = result.get("verified", False)
                status = "VERIFIED" if verified else "FAILED"
        except Exception as e:
            status = f"ERROR: {e}"
            result = {}

        return task_name, status, result

    def run(
        self,
        project_root: str | Path,
        progress_callback: (
            Callable[[str, str, int, int], None] | None
        ) = None,
        cancel_event: threading.Event | None = None,
    ) -> dict[str, Any]:
        project_root = Path(project_root)
        output_dir = project_root / "results" / self.config.output_dir_name
        output_dir.mkdir(parents=True, exist_ok=True)

        config_json = self.config.to_config_json()
        with open(output_dir / "config.json", "w", encoding="utf-8") as f:
            json.dump(config_json, f, indent=2)

        tasks_dir = project_root / self.config.tasks_dir
        task_files = sorted(tasks_dir.glob("*.rs"))
        total = len(task_files)

        print(f"Experiment: {self.config.name}")
        print(f"Skills Config: {self.config.skills_config}")
        print(f"Model: {self.config.agent.model}")
        print(f"Total tasks: {total}")
        print(f"Parallel workers: {self.config.parallel}")

        if self.config.force:
            for f in output_dir.glob("*.result.json"):
                f.unlink()
            for f in output_dir.glob("*.stream.*"):
                f.unlink()
        tasks_to_run = [
            task for task in task_files if not (output_dir / f"{task.stem}.result.json").exists()
        ]
        skipped = total - len(tasks_to_run)
        print(f"Tasks to run: {len(tasks_to_run)} (skipped: {skipped})")
        if progress_callback:
            progress_callback("starting", "RUNNING", skipped, total)

        if tasks_to_run:
            verus_path = config_json.get("verus_path", "verus")
            if verus_path == "auto-detect":
                _runner = VerusRunner()
                try:
                    verus_path = _runner.find_verus(str(project_root))
                except Exception:
                    verus_path = "verus"

            progress_lock = threading.Lock()
            done_count = 0

            max_workers = min(self.config.parallel, len(tasks_to_run))

            if max_workers <= 1:
                self._run_sequential(
                    tasks_to_run,
                    output_dir,
                    verus_path,
                    project_root,
                    skipped,
                    total,
                    progress_callback,
                    cancel_event,
                )
            else:
                with ThreadPoolExecutor(
                    max_workers=max_workers
                ) as executor:
                    futures = {
                        executor.submit(
                            self._run_single_task,
                            task_file,
                            output_dir,
                            verus_path,
                            project_root,
                        ): task_file
                        for task_file in tasks_to_run
                    }

                    for future in as_completed(futures):
                        if cancel_event and cancel_event.is_set():
                            for f in futures:
                                f.cancel()
                            print("  [PAUSED] Stopping after in-flight tasks complete.")
                            break

                        task_file = futures[future]
                        try:
                            task_name, status, _result = future.result()
                        except Exception as e:
                            task_name = task_file.stem
                            status = f"ERROR: {e}"

                        with progress_lock:
                            done_count += 1
                            current_done = done_count + skipped
                        print(
                            f"  [{current_done}/{total}] "
                            f"{task_name}: {status}"
                        )
                        if progress_callback:
                            progress_callback(
                                task_name, status, current_done, total
                            )

        print("Collecting results...")
        summary = self.collector.collect(str(output_dir))

        summary_path = output_dir / "summary.json"
        with open(summary_path, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)
        print(f"Summary written to: {summary_path}")

        return summary

    def _run_sequential(
        self,
        tasks_to_run: list[Path],
        output_dir: Path,
        verus_path: str,
        project_root: Path,
        skipped: int,
        total: int,
        progress_callback: (
            Callable[[str, str, int, int], None] | None
        ),
        cancel_event: threading.Event | None = None,
    ) -> None:
        workspace_mgr = WorkspaceManager(project_root)
        task_runner = TaskRunner(
            agent=self.agent,
            extractor=self.extractor,
            workspace_manager=workspace_mgr,
            verus_path=verus_path,
        )

        done = 0
        for task_file in tasks_to_run:
            if cancel_event and cancel_event.is_set():
                print("  [PAUSED] Stopping after current task.")
                break

            task_name = task_file.stem
            print(
                f"  [{done + skipped + 1}/{total}] "
                f"Running {task_name}..."
            )
            if progress_callback:
                progress_callback(task_name, "RUNNING", done + skipped, total)

            try:
                result = task_runner.run(
                    task_file=task_file,
                    output_dir=output_dir,
                    skills_config=str(self.config.skills_config),
                    task_timeout=self.config.task_timeout_seconds,
                    custom_prompt=self.config.custom_prompt,
                )
                if self.config.is_proof_maintenance:
                    status = (
                        "IMPROVED"
                        if result.get("accepted_improvement", False)
                        else "VERIFIED_NO_IMPROVEMENT"
                        if result.get("verified", False)
                        else "FAILED"
                    )
                else:
                    verified = result.get("verified", False)
                    status = "VERIFIED" if verified else "FAILED"
            except Exception as e:
                status = f"ERROR: {e}"

            done += 1
            print(
                f"  [{done + skipped}/{total}] {task_name}: {status}"
            )
            if progress_callback:
                progress_callback(
                    task_name, status, done + skipped, total
                )

        workspace_mgr.cleanup_all()
