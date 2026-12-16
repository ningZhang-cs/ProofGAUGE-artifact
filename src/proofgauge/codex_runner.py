from __future__ import annotations

import functools
import json
import re
import subprocess
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any


VALID_REASONING_EFFORTS = frozenset({"low", "medium", "high", "xhigh", "max", "ultra"})

_CODEX_TOOL_ITEM_TYPES = frozenset({
    "command_execution",
    "file_change",
    "mcp_tool_call",
    "web_search",
})


@dataclass
class CodexRunMetrics:
    total_input_tokens: int = 0
    cached_input_tokens: int = 0
    cache_write_input_tokens: int = 0
    total_output_tokens: int = 0
    reasoning_output_tokens: int = 0
    total_tokens: int = 0
    non_cached_tokens: int = 0
    total_turns: int = 0
    tool_calls: int = 0
    agent_messages: int = 0
    model: str = ""
    reasoning_effort: str = ""
    codex_cli_version: str = ""
    session_id: str = ""
    timed_out: bool = False
    token_source: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@functools.lru_cache(maxsize=1)
def detect_codex_cli_version() -> str:
    try:
        proc = subprocess.run(
            ["codex", "--version"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
            stdin=subprocess.DEVNULL,
        )
        out = (proc.stdout or proc.stderr or "").strip()
        if out:
            return out.splitlines()[0].strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return ""


def build_codex_exec_command(
    *,
    prompt: str,
    workdir: str | Path,
    last_message_path: str | Path,
    model: str | None = None,
    reasoning_effort: str | None = "high",
    sandbox: str = "workspace-write",
    approval: str | None = "never",
    profile: str | None = None,
    add_dirs: list[str | Path] | None = None,
    json_output: bool = True,
) -> list[str]:
    """Build a unified, non-interactive `codex exec` command compatible with Codex CLI 0.132+ / 0.174+."""
    cmd: list[str] = ["codex"]
    if profile:
        cmd.extend(["-p", profile])
    cmd.append("exec")
    # Pass approval_policy and model_reasoning_effort via -c after `exec` so
    # `--ignore-user-config` cannot reset approval back to `on-request`.
    if approval:
        cmd.extend(["-c", f'approval_policy="{approval}"'])
    if reasoning_effort:
        cmd.extend(["-c", f'model_reasoning_effort="{reasoning_effort}"'])
    cmd.extend([
        "--ignore-user-config",
        "--skip-git-repo-check",
        "--sandbox",
        sandbox,
        "-C",
        str(workdir),
    ])
    if model:
        cmd.extend(["-m", model])
    if json_output:
        cmd.append("--json")
    cmd.extend(["--output-last-message", str(last_message_path)])
    for directory in add_dirs or []:
        if directory:
            cmd.extend(["--add-dir", str(directory)])
    cmd.append(prompt)
    return cmd


def is_codex_jsonl_stream(stream_path: str | Path) -> bool:
    path = Path(stream_path)
    if not path.is_file():
        return False
    try:
        with path.open(encoding="utf-8", errors="replace") as handle:
            for line in handle:
                stripped = line.strip()
                if not stripped:
                    continue
                if not stripped.startswith("{"):
                    return False
                try:
                    entry = json.loads(stripped)
                except json.JSONDecodeError:
                    return False
                etype = str(entry.get("type", ""))
                return etype.startswith(("thread.", "turn.", "item.")) or etype == "error"
    except OSError:
        return False
    return False


def parse_codex_stream(
    stream_path: str | Path,
    *,
    stderr_path: str | Path | None = None,
    model: str = "",
    reasoning_effort: str = "",
) -> CodexRunMetrics:
    """Parse either `codex exec --json` JSONL output or legacy Codex TUI stderr text."""
    path = Path(stream_path)
    if stderr_path is None:
        s = str(path)
        if s.endswith(".stream.jsonl"):
            stderr_candidate = Path(s.replace(".stream.jsonl", ".stderr.txt"))
        elif s.endswith(".stream.txt"):
            stderr_candidate = Path(s.replace(".stream.txt", ".stderr.txt"))
        else:
            stderr_candidate = Path(s + ".stderr")
    else:
        stderr_candidate = Path(stderr_path)

    metrics = CodexRunMetrics(
        model=model,
        reasoning_effort=reasoning_effort,
        codex_cli_version=detect_codex_cli_version(),
    )

    stderr_text = ""
    if stderr_candidate.is_file():
        try:
            stderr_text = stderr_candidate.read_text(encoding="utf-8", errors="replace")
        except OSError:
            stderr_text = ""

    stdout_text = ""
    if path.is_file():
        try:
            stdout_text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            stdout_text = ""

    if (
        "[TIMEOUT]" in stdout_text
        or "[TIMEOUT]" in stderr_text
        or "Timed out after" in stderr_text
    ):
        metrics.timed_out = True

    if is_codex_jsonl_stream(path):
        _parse_codex_jsonl(stdout_text, metrics)
        return metrics

    _parse_codex_text(stdout_text, stderr_text, metrics)
    return metrics


def _parse_codex_jsonl(stdout_text: str, metrics: CodexRunMetrics) -> None:
    turn_started = 0
    saw_usage = False
    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        if not line or not line.startswith("{"):
            continue
        try:
            entry = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(entry, dict):
            continue
        etype = str(entry.get("type", ""))
        if etype == "thread.started":
            tid = entry.get("thread_id")
            if tid:
                metrics.session_id = str(tid)
        elif etype == "turn.started":
            turn_started += 1
        elif etype == "item.completed":
            item = entry.get("item")
            if isinstance(item, dict):
                itype = str(item.get("type", ""))
                if itype in _CODEX_TOOL_ITEM_TYPES:
                    metrics.tool_calls += 1
                elif itype == "agent_message":
                    metrics.agent_messages += 1
        elif etype == "turn.completed":
            usage = entry.get("usage")
            if isinstance(usage, dict):
                saw_usage = True
                in_tok = int(usage.get("input_tokens") or 0)
                cached_tok = int(usage.get("cached_input_tokens") or 0)
                cache_write_tok = int(usage.get("cache_write_input_tokens") or 0)
                out_tok = int(usage.get("output_tokens") or 0)
                reason_tok = int(usage.get("reasoning_output_tokens") or 0)
                metrics.total_input_tokens += in_tok
                metrics.cached_input_tokens += cached_tok
                metrics.cache_write_input_tokens += cache_write_tok
                metrics.total_output_tokens += out_tok
                metrics.reasoning_output_tokens += reason_tok

    if saw_usage:
        metrics.total_tokens = metrics.total_input_tokens + metrics.total_output_tokens
        non_cached_in = max(0, metrics.total_input_tokens - metrics.cached_input_tokens)
        metrics.non_cached_tokens = non_cached_in + metrics.total_output_tokens
        metrics.token_source = "codex_json"

    if turn_started > 0 or metrics.tool_calls > 0 or metrics.agent_messages > 0:
        # Each tool call triggers an additional model round-trip; report a
        # consistent turn count across both Verus and Rocq.
        metrics.total_turns = max(turn_started, metrics.tool_calls + 1, metrics.agent_messages)


def _parse_codex_text(stdout_text: str, stderr_text: str, metrics: CodexRunMetrics) -> None:
    tui_content = stderr_text if stderr_text else stdout_text
    for line in tui_content.splitlines():
        stripped = line.strip()
        if stripped.startswith("model:") and not metrics.model:
            metrics.model = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("session id:") and not metrics.session_id:
            metrics.session_id = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("reasoning effort:") and not metrics.reasoning_effort:
            metrics.reasoning_effort = stripped.split(":", 1)[1].strip()

    matches = re.findall(r"tokens\s+used\s*\n\s*([0-9][0-9,]*)", tui_content, flags=re.IGNORECASE)
    if not matches:
        matches = re.findall(r"tokens\s+used[:\s]+([0-9][0-9,]*)", tui_content, flags=re.IGNORECASE)
    if matches:
        val = int(matches[-1].replace(",", ""))
        metrics.total_tokens = val
        metrics.non_cached_tokens = val
        metrics.token_source = "stderr"

    codex_turns = len(re.findall(r"^\s*codex\s*$", tui_content, flags=re.MULTILINE))
    metrics.total_turns = max(codex_turns, 1) if tui_content.strip() else 0

    exec_count = len(re.findall(r"^exec\n/bin/", tui_content, flags=re.MULTILINE))
    running_count = len(re.findall(r"^Running:.*$", tui_content, flags=re.MULTILINE))
    shell_count = len(re.findall(r"^\$ .*$", tui_content, flags=re.MULTILINE))
    metrics.tool_calls = exec_count or max(running_count, shell_count)
