from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any

from proofgauge.agy_runner import (
    is_agy_json_output,
    parse_agy_output,
)
from proofgauge.codex_runner import (
    CodexRunMetrics,
    is_codex_jsonl_stream,
    parse_codex_stream,
)


@dataclass
class StreamMetrics:
    total_input_tokens: int = 0
    total_output_tokens: int = 0
    total_tokens: int = 0
    cached_input_tokens: int = 0
    cache_write_input_tokens: int = 0
    reasoning_output_tokens: int = 0
    non_cached_tokens: int = 0
    total_turns: int = 0
    tool_calls: int = 0
    cost_usd: float = 0.0
    model: str = ""
    reasoning_effort: str = ""
    codex_cli_version: str = ""
    session_id: str = ""
    timed_out: bool = False
    token_source: str = ""

    @classmethod
    def from_codex(cls, codex: CodexRunMetrics) -> "StreamMetrics":
        metrics = cls(
            total_input_tokens=codex.total_input_tokens,
            total_output_tokens=codex.total_output_tokens,
            total_tokens=codex.total_tokens,
            cached_input_tokens=codex.cached_input_tokens,
            cache_write_input_tokens=codex.cache_write_input_tokens,
            reasoning_output_tokens=codex.reasoning_output_tokens,
            non_cached_tokens=codex.non_cached_tokens,
            total_turns=codex.total_turns,
            tool_calls=codex.tool_calls,
            model=codex.model,
            reasoning_effort=codex.reasoning_effort,
            codex_cli_version=codex.codex_cli_version,
            session_id=codex.session_id,
            timed_out=codex.timed_out,
            token_source=codex.token_source,
        )
        metrics.cost_usd = _estimate_codex_cost(metrics)
        return metrics

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "total_input_tokens": self.total_input_tokens,
            "total_output_tokens": self.total_output_tokens,
            "total_tokens": self.total_tokens,
            "total_turns": self.total_turns,
            "tool_calls": self.tool_calls,
            "cost_usd": self.cost_usd,
        }
        if self.cached_input_tokens:
            d["cached_input_tokens"] = self.cached_input_tokens
        if self.cache_write_input_tokens:
            d["cache_write_input_tokens"] = self.cache_write_input_tokens
        if self.reasoning_output_tokens:
            d["reasoning_output_tokens"] = self.reasoning_output_tokens
        if self.non_cached_tokens:
            d["non_cached_tokens"] = self.non_cached_tokens
        if self.model:
            d["model"] = self.model
        if self.reasoning_effort:
            d["reasoning_effort"] = self.reasoning_effort
        if self.codex_cli_version:
            d["codex_cli_version"] = self.codex_cli_version
        if self.session_id:
            d["session_id"] = self.session_id
        if self.timed_out:
            d["timed_out"] = True
        if self.token_source:
            d["token_source"] = self.token_source
        return d


_CODEX_INPUT_PRICE_PER_M = 1.50
_CODEX_CACHED_PRICE_PER_M = 0.375
_CODEX_OUTPUT_PRICE_PER_M = 6.00
_CODEX_BLENDED_PRICE_PER_M = 2.50


def _estimate_codex_cost(metrics: StreamMetrics) -> float:
    if metrics.total_input_tokens > 0 or metrics.total_output_tokens > 0:
        non_cached = max(0, metrics.total_input_tokens - metrics.cached_input_tokens)
        return round(
            non_cached * _CODEX_INPUT_PRICE_PER_M / 1_000_000
            + metrics.cached_input_tokens * _CODEX_CACHED_PRICE_PER_M / 1_000_000
            + metrics.total_output_tokens * _CODEX_OUTPUT_PRICE_PER_M / 1_000_000,
            4,
        )
    if metrics.total_tokens > 0:
        return round(metrics.total_tokens * _CODEX_BLENDED_PRICE_PER_M / 1_000_000, 4)
    return 0.0


def detect_format(stream_path: str) -> str:
    try:
        with open(stream_path, encoding="utf-8", errors="replace") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                if line.startswith("{"):
                    return "json"
                return "text"
    except FileNotFoundError:
        pass
    return "text"


class CodexTextParser:
    @staticmethod
    def parse(
        stream_path: str,
        stderr_path: str | None = None,
    ) -> StreamMetrics:
        codex = parse_codex_stream(stream_path, stderr_path=stderr_path)
        return StreamMetrics.from_codex(codex)


class StreamJsonParser:
    @staticmethod
    def parse(stream_path: str) -> StreamMetrics:
        if is_agy_json_output(stream_path):
            return StreamMetrics.from_codex(parse_agy_output(stream_path))
        if is_codex_jsonl_stream(stream_path):
            return StreamMetrics.from_codex(parse_codex_stream(stream_path))

        metrics = StreamMetrics()
        per_msg_in = 0
        per_msg_cache_read = 0
        per_msg_cache_write = 0
        per_msg_out = 0
        saw_result_usage = False

        try:
            with open(stream_path, encoding="utf-8", errors="replace") as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        entry = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    if not isinstance(entry, dict):
                        continue

                    entry_type = entry.get("type", "")
                    part = entry.get("part", {})

                    if entry_type == "step_start":
                        metrics.total_turns += 1

                    if entry_type == "tool_call":
                        metrics.tool_calls += 1

                    if entry_type == "step_finish" and isinstance(part, dict):
                        tokens = part.get("tokens", {})
                        if isinstance(tokens, dict) and tokens:
                            if tokens.get("total"):
                                metrics.total_tokens += int(tokens.get("total", 0))
                            metrics.total_input_tokens += int(tokens.get("input", 0))
                            metrics.total_output_tokens += int(tokens.get("output", 0))
                            metrics.reasoning_output_tokens += int(tokens.get("reasoning", 0))
                            cache = tokens.get("cache")
                            if isinstance(cache, dict):
                                metrics.cached_input_tokens += int(cache.get("read", 0))
                                metrics.cache_write_input_tokens += int(cache.get("write", 0))
                            metrics.token_source = "opencode_json"
                        cost = part.get("cost", 0)
                        if cost:
                            metrics.cost_usd += float(cost)

                    if entry_type == "system" and entry.get("model") and not metrics.model:
                        metrics.model = str(entry["model"])
                    if entry.get("session_id") and not metrics.session_id:
                        metrics.session_id = str(entry["session_id"])

                    if entry_type == "assistant":
                        metrics.total_turns += 1
                        msg = entry.get("message")
                        if isinstance(msg, dict):
                            if msg.get("model") and not metrics.model:
                                metrics.model = str(msg["model"])
                            content = msg.get("content")
                            if isinstance(content, list):
                                for block in content:
                                    if isinstance(block, dict) and block.get("type") == "tool_use":
                                        metrics.tool_calls += 1
                            usage = msg.get("usage")
                            if isinstance(usage, dict):
                                per_msg_in += int(usage.get("input_tokens", 0) or 0)
                                per_msg_cache_read += int(usage.get("cache_read_input_tokens", 0) or 0)
                                per_msg_cache_write += int(usage.get("cache_creation_input_tokens", 0) or 0)
                                per_msg_out += int(usage.get("output_tokens", 0) or 0)

                    if entry_type == "result":
                        usage = entry.get("usage", {})
                        if isinstance(usage, dict) and usage:
                            saw_result_usage = True
                            in_uncached = int(usage.get("input_tokens", 0) or 0)
                            cache_read = int(usage.get("cache_read_input_tokens", 0) or 0)
                            cache_write = int(usage.get("cache_creation_input_tokens", 0) or 0)
                            out_tok = int(usage.get("output_tokens", 0) or 0)
                            metrics.cached_input_tokens = max(metrics.cached_input_tokens, cache_read)
                            metrics.cache_write_input_tokens = max(metrics.cache_write_input_tokens, cache_write)
                            metrics.total_input_tokens = max(
                                metrics.total_input_tokens,
                                in_uncached + cache_read + cache_write,
                            )
                            metrics.total_output_tokens = max(metrics.total_output_tokens, out_tok)
                            metrics.non_cached_tokens = max(metrics.non_cached_tokens, in_uncached + out_tok)
                            metrics.token_source = "claude_json"
                        if "total_cost_usd" in entry and entry["total_cost_usd"] is not None:
                            metrics.cost_usd = float(entry["total_cost_usd"])
                        elif "cost_usd" in entry and entry["cost_usd"] is not None:
                            metrics.cost_usd = float(entry["cost_usd"])

                    if entry_type == "tool_use":
                        metrics.tool_calls += 1

        except FileNotFoundError:
            pass

        if not saw_result_usage and (per_msg_in or per_msg_cache_read or per_msg_cache_write or per_msg_out):
            metrics.cached_input_tokens = max(metrics.cached_input_tokens, per_msg_cache_read)
            metrics.cache_write_input_tokens = max(metrics.cache_write_input_tokens, per_msg_cache_write)
            metrics.total_input_tokens = max(
                metrics.total_input_tokens,
                per_msg_in + per_msg_cache_read + per_msg_cache_write,
            )
            metrics.total_output_tokens = max(metrics.total_output_tokens, per_msg_out)
            metrics.non_cached_tokens = max(metrics.non_cached_tokens, per_msg_in + per_msg_out)
            if not metrics.token_source:
                metrics.token_source = "claude_json_messages"

        if metrics.total_tokens == 0:
            metrics.total_tokens = metrics.total_input_tokens + metrics.total_output_tokens
        if metrics.non_cached_tokens == 0 and metrics.total_tokens > 0:
            metrics.non_cached_tokens = (
                max(0, metrics.total_input_tokens - metrics.cached_input_tokens)
                + metrics.total_output_tokens
            )

        if metrics.cost_usd == 0.0 and (
            metrics.total_input_tokens > 0 or metrics.total_output_tokens > 0
        ):
            non_cached_in = max(
                0,
                metrics.total_input_tokens - metrics.cached_input_tokens - metrics.cache_write_input_tokens,
            )
            metrics.cost_usd = round(
                non_cached_in * 3.0 / 1_000_000
                + metrics.cached_input_tokens * 0.30 / 1_000_000
                + metrics.cache_write_input_tokens * 3.75 / 1_000_000
                + metrics.total_output_tokens * 15.0 / 1_000_000,
                4,
            )

        return metrics
