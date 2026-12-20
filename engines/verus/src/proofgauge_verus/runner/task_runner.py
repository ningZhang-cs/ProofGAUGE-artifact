from __future__ import annotations

import json
import os
import shutil
import time
from contextlib import suppress
from pathlib import Path
from typing import Any

from proofgauge.agent_retry import read_attempts, within_budget
from proofgauge_verus.core.protocols import CLIAgent, ResultExtractor
from proofgauge_verus.runner.prompts import PromptBuilder
from proofgauge_verus.runner.workspace import WorkspaceManager


class TaskRunner:
    def __init__(
        self,
        agent: CLIAgent,
        extractor: ResultExtractor,
        workspace_manager: WorkspaceManager,
        verus_path: str,
    ):
        self.agent = agent
        self.extractor = extractor
        self.workspace_manager = workspace_manager
        self.verus_path = verus_path

    def run(
        self,
        task_file: str | Path,
        output_dir: str | Path,
        skills_config: str,
        task_timeout: int = 300,
        custom_prompt: str | None = None,
    ) -> dict[str, Any]:
        task_path = Path(task_file)
        out_path = Path(output_dir)
        task_name = task_path.stem

        json_stream_agents = {"claude-code", "opencode", "codex-cli"}
        stream_ext = ".stream.jsonl" if self.agent.agent_type in json_stream_agents else ".stream.txt"

        stream_path = out_path / f"{task_name}{stream_ext}"
        result_path = out_path / f"{task_name}.result.json"

        workspace = self.workspace_manager.create_workspace(
            task_name, skills_config, task_file
        )

        try:
            is_proof_maintenance = skills_config == "proof_maintenance"
            if custom_prompt:
                prompt = custom_prompt.replace("{verus_path}", self.verus_path)
            elif is_proof_maintenance:
                prompt = PromptBuilder.proof_maintenance_prompt(self.verus_path)
            else:
                prompt = PromptBuilder.verification_prompt(
                    self.verus_path, skills_config=skills_config
                )

            verus_dir = os.path.dirname(self.verus_path)
            extra_args = {"add_dirs": [verus_dir]} if verus_dir else None

            start_time = time.monotonic()
            exit_code = self.agent.run(
                prompt=prompt,
                workdir=str(workspace),
                output_path=str(stream_path),
                timeout=task_timeout,
                extra_args=extra_args,
            )
            attempts = read_attempts(stream_path)
            elapsed = sum(a["elapsed_seconds"] for a in attempts) if attempts else time.monotonic() - start_time
            result_budget_ok = within_budget(attempts, elapsed, task_timeout)

            agent_timed_out = exit_code == -1
            stream_size = (
                stream_path.stat().st_size if stream_path.exists() else 0
            )
            agent_ran = stream_size > 0
            workspace_task = workspace / "task.rs"

            code_changed = False
            with suppress(OSError):
                code_changed = workspace_task.read_bytes() != task_path.read_bytes()

            result = self.extractor.extract(
                stream_path=str(stream_path),
                task_path=str(workspace / "task.rs"),
                original_path=(
                    str(workspace / "original.rs")
                    if is_proof_maintenance
                    else None
                ),
                elapsed_seconds=elapsed,
                verus_path=self.verus_path,
            )

            result["agent_attempts"] = attempts
            result["agent_timeout_seconds"] = task_timeout
            result["agent_elapsed_seconds"] = elapsed
            result["within_budget"] = result_budget_ok
            result["agent_exit_code"] = exit_code
            result["agent_ran"] = agent_ran
            result["stream_bytes"] = stream_size
            result["agent_success"] = bool(exit_code == 0 and agent_ran)
            result["code_changed"] = code_changed
            result["verified_after_change"] = bool(
                result.get("verified", False) and code_changed
            )

            if agent_timed_out or not result_budget_ok:
                result["timeout"] = True
                result["agent_success"] = False
                result["verified_after_change"] = False

            if is_proof_maintenance:
                maintained_path = out_path / f"{task_name}.maintained.rs"
                if workspace_task.exists():
                    shutil.copy2(str(workspace_task), str(maintained_path))

                original_path = out_path / f"{task_name}.original.rs"
                workspace_original = workspace / "original.rs"
                if workspace_original.exists():
                    shutil.copy2(str(workspace_original), str(original_path))

            final_code_path = out_path / f"{task_name}.final.rs"
            if workspace_task.exists():
                shutil.copy2(str(workspace_task), str(final_code_path))

            with open(result_path, "w", encoding="utf-8") as f:
                json.dump(result, f, indent=2)

            return result

        finally:
            self.workspace_manager.cleanup_workspace(workspace)
