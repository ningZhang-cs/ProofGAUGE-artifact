from __future__ import annotations

import os
import json
import subprocess
import threading
from pathlib import Path
from typing import Any

from proofgauge.agent_retry import run_with_network_retry
from proofgauge_verus.agents.process import _kill_process_tree
from proofgauge_verus.core.protocols import CLIAgent
from proofgauge_verus.extractors.stream_parsers import StreamJsonParser, StreamMetrics


class OpenCodeAgent(CLIAgent):
    def __init__(
        self,
        model: str | None = None,
        *,
        skip_permissions: bool = True,
    ):
        self._model = model or "openrouter/deepseek/deepseek-v4-flash"
        self._skip_permissions = skip_permissions
        self._active_lock = threading.Lock()
        self._active_procs: set[subprocess.Popen] = set()
        self._cancel_requested = False

    @property
    def agent_type(self) -> str:
        return "opencode"

    def _run_once(
        self,
        cmd: list[str],
        workdir: str,
        output_path: str,
        stderr_path: str,
        timeout: int,
        env: dict[str, str],
    ) -> int:
        with (
            open(output_path, "w", encoding="utf-8") as outfile,
            open(stderr_path, "w", encoding="utf-8") as errfile,
        ):
            proc = subprocess.Popen(
                cmd,
                stdout=outfile,
                stderr=errfile,
                cwd=workdir,
                start_new_session=True,
                env=env,
            )
            with self._active_lock:
                self._active_procs.add(proc)

            try:
                exit_code = proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                _kill_process_tree(proc)
                exit_code = -1
            finally:
                with self._active_lock:
                    self._active_procs.discard(proc)

        return exit_code

    def cancel_running(self) -> int:
        self._cancel_requested = True
        with self._active_lock:
            procs = list(self._active_procs)
        for proc in procs:
            _kill_process_tree(proc)
        return len(procs)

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
        self._cancel_requested = False
        effective_model = model or self._model
        prompt = self._prepare_workspace(workdir, prompt, extra_args or {})
        stream_path = Path(output_path)
        stream_path.parent.mkdir(parents=True, exist_ok=True)
        stderr_path = str(stream_path).replace(".stream.jsonl", ".stderr.txt")
        if stderr_path == str(stream_path):
            stderr_path = str(stream_path) + ".stderr"

        cmd = [
            "opencode",
            "--pure",
            "run",
            "--format",
            "json",
            "--dir",
            workdir,
        ]
        if effective_model:
            cmd.extend(["--model", effective_model])
        if self._skip_permissions:
            cmd.append("--dangerously-skip-permissions")
        cmd.append(prompt)

        env = self._subprocess_env()

        execution = run_with_network_retry(
            lambda limit: self._run_once(cmd, workdir, str(stream_path), stderr_path, limit, env),
            stdout=Path(output_path),
            stderr=Path(stderr_path),
            timeout=timeout,
            cancelled=lambda: self._cancel_requested,
        )
        return execution.exit_code

    def parse_output(self, output_path: str) -> StreamMetrics:
        return StreamJsonParser.parse(output_path)

    def _prepare_workspace(
        self,
        workdir: str,
        prompt: str,
        extra_args: dict[str, Any],
    ) -> str:
        workspace = Path(workdir)
        shim_dir = workspace / ".proofgauge-bin"
        for add_dir in extra_args.get("add_dirs", []) or []:
            verus_path = Path(add_dir) / "verus"
            if not verus_path.is_file():
                continue
            shim_dir.mkdir(parents=True, exist_ok=True)
            shim = shim_dir / "verus"
            shim.write_text(
                f"#!/bin/sh\nexec {str(verus_path)!r} \"$@\"\n",
                encoding="utf-8",
            )
            shim.chmod(0o755)
            prompt = prompt.replace(str(verus_path), "./.proofgauge-bin/verus")
        return prompt

    def _subprocess_env(self) -> dict[str, str]:
        env = os.environ.copy()
        env["OPENCODE_CONFIG_CONTENT"] = json.dumps(_opencode_config())
        env["OPENCODE_DISABLE_CLAUDE_CODE"] = "true"
        env["OPENCODE_DISABLE_CLAUDE_CODE_PROMPT"] = "true"
        env["OPENCODE_DISABLE_CLAUDE_CODE_SKILLS"] = "true"
        env["OPENCODE_DISABLE_DEFAULT_PLUGINS"] = "true"
        return env


def _opencode_config() -> dict[str, Any]:
    return {
        "$schema": "https://opencode.ai/config.json",
        "permission": {
            "*": "allow",
            "external_directory": {"*": "deny"},
            "task": "deny",
            "webfetch": "deny",
            "websearch": "deny",
        },
    }
