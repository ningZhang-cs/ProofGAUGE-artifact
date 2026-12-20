from __future__ import annotations

import functools
import json
import subprocess
from pathlib import Path

from proofgauge.codex_runner import CodexRunMetrics


@functools.lru_cache(maxsize=1)
def detect_agy_cli_version() -> str:
    try:
        proc = subprocess.run(
            ["agy", "--version"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
            stdin=subprocess.DEVNULL,
        )
        out = (proc.stdout or proc.stderr or "").strip()
        if out:
            return f"agy {out.splitlines()[0].strip()}"
    except (OSError, subprocess.SubprocessError):
        pass
    return "agy"


def build_agy_print_command(
    *,
    prompt: str,
    model: str | None = None,
    reasoning_effort: str | None = None,
    timeout_seconds: int = 300,
    add_dirs: list[str | Path] | None = None,
    output_format: str = "json",
) -> list[str]:
    """Build a unified, non-interactive `agy --print=...` command."""
    cmd: list[str] = ["agy"]
    if model:
        cmd.extend(["--model", model])
    # Only pass --effort if the model slug does not already encode an effort tier
    if reasoning_effort and not (
        model and any(model.endswith(f"-{lvl}") for lvl in ("none", "low", "medium", "high", "xhigh", "max"))
    ):
        cmd.extend(["--effort", reasoning_effort])
    cmd.extend([
        "--dangerously-skip-permissions",
        "--disable-slash-commands",
        "--print-timeout",
        f"{int(timeout_seconds)}s",
        "--output-format",
        output_format,
    ])
    for directory in add_dirs or []:
        if directory:
            cmd.extend(["--add-dir", str(directory)])
    cmd.append(f"--print={prompt}")
    return cmd


def is_agy_json_output(stream_path: str | Path) -> bool:
    path = Path(stream_path)
    if not path.is_file():
        return False
    try:
        raw = path.read_text(encoding="utf-8", errors="replace").strip()
        if not raw:
            return False
        payload = json.loads(raw)
        return isinstance(payload, dict) and "conversation_id" in payload and "usage" in payload
    except (OSError, ValueError):
        return False


def parse_agy_output(
    stream_path: str | Path,
    *,
    stderr_path: str | Path | None = None,
    last_message_path: str | Path | None = None,
    model: str = "",
    reasoning_effort: str = "",
) -> CodexRunMetrics:
    """Parse `agy --output-format json` stdout into unified run metrics."""
    metrics = CodexRunMetrics(
        model=model,
        reasoning_effort=reasoning_effort,
        codex_cli_version=detect_agy_cli_version(),
    )
    path = Path(stream_path)
    if path.is_file():
        raw = path.read_text(encoding="utf-8", errors="replace").strip()
        payload = None
        if raw:
            try:
                payload = json.loads(raw)
            except json.JSONDecodeError:
                # Fallback: scan last JSON line if any prefix log appeared
                for line in reversed(raw.splitlines()):
                    s = line.strip()
                    if s.startswith("{") and s.endswith("}"):
                        try:
                            payload = json.loads(s)
                            break
                        except json.JSONDecodeError:
                            continue
        if isinstance(payload, dict):
            metrics.session_id = str(payload.get("conversation_id") or "")
            num_turns = payload.get("num_turns")
            if isinstance(num_turns, int):
                metrics.total_turns = num_turns
            resp = payload.get("response")
            if isinstance(resp, str):
                metrics.agent_messages = 1
                if last_message_path is not None:
                    Path(last_message_path).write_text(resp, encoding="utf-8")
            usage = payload.get("usage")
            if isinstance(usage, dict):
                inp = int(usage.get("input_tokens") or 0)
                out = int(usage.get("output_tokens") or 0)
                cached = int(usage.get("cache_read_tokens") or 0)
                thinking = int(usage.get("thinking_tokens") or 0)
                metrics.total_input_tokens = inp + cached
                metrics.cached_input_tokens = cached
                metrics.total_output_tokens = out
                metrics.reasoning_output_tokens = thinking
                metrics.non_cached_tokens = inp + out
                metrics.total_tokens = inp + cached + out
                metrics.token_source = "agy_json_usage"
    if stderr_path is not None:
        sp = Path(stderr_path)
        if sp.is_file():
            err_txt = sp.read_text(encoding="utf-8", errors="replace")
            if "[TIMEOUT]" in err_txt or "Timed out after" in err_txt:
                metrics.timed_out = True
    return metrics
