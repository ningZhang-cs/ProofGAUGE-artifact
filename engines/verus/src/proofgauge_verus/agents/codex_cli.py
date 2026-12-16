from __future__ import annotations

import subprocess
import threading
from pathlib import Path
from typing import Any

from proofgauge.agent_retry import run_with_network_retry
from proofgauge.codex_runner import (
    build_codex_exec_command,
    parse_codex_stream,
)
from proofgauge_verus.agents.process import _kill_process_tree
from proofgauge_verus.core.protocols import CLIAgent
from proofgauge_verus.extractors.stream_parsers import StreamMetrics


class CodexCliAgent(CLIAgent):
    def __init__(
        self,
        model: str = "gpt-6.1-terra",
        *,
        reasoning_effort: str | None = "high",
        sandbox: str = "workspace-write",
        approval: str = "never",
        profile: str | None = None,
    ):
        self._model = model or "gpt-6.1-terra"
        self._reasoning_effort = reasoning_effort or "high"
        self._sandbox = sandbox
        self._approval = approval
        self._profile = profile
        self._active_lock = threading.Lock()
        self._active_procs: set[subprocess.Popen] = set()
        self._cancel_requested = False

    @property
    def agent_type(self) -> str:
        return "codex-cli"

    def _run_once(
        self,
        cmd: list[str],
        workdir: str,
        output_path: str,
        stderr_path: str,
        timeout: int,
    ) -> int:
        with (
            open(output_path, "w", encoding="utf-8") as outfile,
            open(stderr_path, "w", encoding="utf-8") as errfile,
        ):
            proc = subprocess.Popen(
                cmd,
                cwd=workdir,
                stdin=subprocess.DEVNULL,
                stdout=outfile,
                stderr=errfile,
                start_new_session=True,
            )
            with self._active_lock:
                self._active_procs.add(proc)

            try:
                exit_code = proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                with open(stderr_path, "a", encoding="utf-8") as f:
                    f.write(f"\n[TIMEOUT] Killing codex after {timeout}s\n")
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
        extra = extra_args or {}
        add_dirs: list[str] = extra.get("add_dirs", [])

        stream_path = Path(output_path)
        stream_path.parent.mkdir(parents=True, exist_ok=True)
        stderr_path = _sibling_path(str(stream_path), ".stderr.txt", ".stderr")
        last_message_path = _sibling_path(str(stream_path), ".last_message.txt", ".last_message")

        cmd = build_codex_exec_command(
            prompt=prompt,
            workdir=workdir,
            last_message_path=last_message_path,
            model=effective_model,
            reasoning_effort=self._reasoning_effort,
            sandbox=self._sandbox,
            approval=self._approval,
            profile=self._profile,
            add_dirs=add_dirs,
            json_output=True,
        )

        execution = run_with_network_retry(
            lambda limit: self._run_once(cmd, workdir, str(stream_path), stderr_path, limit),
            stdout=Path(output_path),
            stderr=Path(stderr_path),
            timeout=timeout,
            last_message=Path(last_message_path),
            cancelled=lambda: self._cancel_requested,
        )
        return execution.exit_code

    def parse_output(self, output_path: str) -> StreamMetrics:
        stderr_path = _sibling_path(output_path, ".stderr.txt", ".stderr")
        codex = parse_codex_stream(
            output_path,
            stderr_path=stderr_path,
            model=self._model,
            reasoning_effort=self._reasoning_effort,
        )
        return StreamMetrics.from_codex(codex)


def _sibling_path(stream_path: str, suffix: str, fallback: str) -> str:
    for ext in (".stream.jsonl", ".stream.txt"):
        if stream_path.endswith(ext):
            return stream_path[: -len(ext)] + suffix
    return stream_path + fallback
