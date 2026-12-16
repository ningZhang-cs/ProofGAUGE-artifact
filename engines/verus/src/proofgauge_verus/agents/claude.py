from __future__ import annotations

import json
import os
import subprocess
import sys
import threading
from pathlib import Path
from typing import Any

from proofgauge.agent_retry import run_with_network_retry
from proofgauge_verus.agents.process import _kill_process_tree
from proofgauge_verus.core.protocols import CLIAgent
from proofgauge_verus.extractors.stream_parsers import StreamJsonParser, StreamMetrics


class ClaudeAgent(CLIAgent):
    def __init__(
        self,
        model: str | None = None,
        permission_mode: str | None = None,
    ):
        self._model = model or "claude-sonnet-4-6"
        self._permission_mode = (
            permission_mode
            if permission_mode is not None
            else os.environ.get("PROOFGAUGE_CLAUDE_PERMISSION_MODE", "bypassPermissions")
        )
        self._active_lock = threading.Lock()
        self._active_procs: set[subprocess.Popen] = set()
        self._cancel_requested = False

    @property
    def agent_type(self) -> str:
        return "claude-code"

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

    def _settings_paths(self, workdir: str) -> list[Path]:
        config_dir = os.environ.get("CLAUDE_CONFIG_DIR")
        user_settings = (
            Path(config_dir).expanduser() / "settings.json"
            if config_dir
            else Path.home() / ".claude" / "settings.json"
        )
        workspace_settings = Path(workdir) / ".claude" / "settings.json"
        workspace_local_settings = Path(workdir) / ".claude" / "settings.local.json"
        return [user_settings, workspace_settings, workspace_local_settings]

    def _load_settings_env(self, workdir: str) -> dict[str, str]:
        loaded: dict[str, str] = {}
        for path in self._settings_paths(workdir):
            if not path.is_file():
                continue
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            env_block = data.get("env") if isinstance(data, dict) else None
            if not isinstance(env_block, dict):
                continue
            for key, value in env_block.items():
                if isinstance(key, str) and isinstance(value, str):
                    loaded[key] = value
        return loaded

    def _subprocess_env(self, workdir: str) -> dict[str, str]:
        env = os.environ.copy()
        env.update(self._load_settings_env(workdir))
        shim_dir = self._ensure_workspace_shims(workdir)
        if shim_dir is not None:
            env["PATH"] = f"{shim_dir}{os.pathsep}{env.get('PATH', '')}"
        return env

    def _ensure_workspace_shims(self, workdir: str) -> str | None:
        try:
            shim_dir = Path(workdir) / ".proofgauge-bin"
            shim_dir.mkdir(parents=True, exist_ok=True)
            python_shim = shim_dir / "python"
            python_shim.write_text(
                f"#!/bin/sh\nexec {sys.executable!r} \"$@\"\n",
                encoding="utf-8",
            )
            python_shim.chmod(0o755)
            return str(shim_dir)
        except OSError:
            return None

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

        cmd = [
            "claude",
            "-p",
            prompt,
            "--output-format",
            "stream-json",
            "--verbose",
        ]

        if effective_model:
            cmd.extend(["--model", effective_model])

        if self._permission_mode:
            cmd.extend(["--permission-mode", self._permission_mode])

        if extra_args:
            for add_dir in extra_args.get("add_dirs", []) or []:
                cmd.extend(["--add-dir", str(add_dir)])

            allowed_tools = extra_args.get("allowed_tools")
            if allowed_tools:
                if isinstance(allowed_tools, str):
                    cmd.extend(["--allowedTools", allowed_tools])
                else:
                    cmd.extend(["--allowedTools", ",".join(allowed_tools)])

        env = self._subprocess_env(workdir)

        stderr_path = output_path.replace(".stream.jsonl", ".stderr.txt")
        if stderr_path == output_path:
            stderr_path = output_path + ".stderr"

        execution = run_with_network_retry(
            lambda limit: self._run_once(cmd, workdir, output_path, stderr_path, limit, env),
            stdout=Path(output_path),
            stderr=Path(stderr_path),
            timeout=timeout,
            cancelled=lambda: self._cancel_requested,
        )
        return execution.exit_code

    def parse_output(self, output_path: str) -> StreamMetrics:
        return StreamJsonParser.parse(output_path)
