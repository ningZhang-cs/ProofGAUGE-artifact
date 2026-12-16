from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def budget_audit(data: Path, seconds: int = 300):
    verus = data / "verus/main_run"
    rocq = data / "rocq"
    inputs = {
        "verus": (verus / "repairs/repair_results.json", verus / "analysis/primary_comparisons.json"),
        "rocq": (rocq / "repair_complete240/repair_results.json", rocq / "analysis_complete240/primary_comparisons.json"),
    }
    rows, summary = [], []
    for arm, (repairs, primary) in inputs.items():
        payload = read_json(repairs)
        attempts = payload["results" if arm == "verus" else "repairs"]
        index = {}
        for trial in attempts:
            if arm == "verus":
                key = (trial["task"], trial["pair_id"], trial["event_id"], trial["variant"])
                result = trial["result"]
                elapsed = result.get("agent_elapsed_seconds", result.get("total_time_seconds"))
            else:
                key = (trial["task_id"], trial["event_id"], trial["variant_id"])
                result = trial["repair_metrics"]
                elapsed = result.get("agent_elapsed_seconds")
            if key in index:
                raise ValueError(f"Duplicate repair: {key}")
            timed_out = bool(result.get("timeout") or result.get("agent_timed_out") or result.get("agent_exit_code") == -1)
            index[key] = (elapsed, timed_out)

        counts = Counter()
        for i, row in enumerate(read_json(primary)["rows"]):
            task, pair, event = row["task"], row["pair_id"], row["event_id"]
            record = {"arm": arm, "row_index": i, "task": task, "pair_id": pair, "event_id": event}
            for side in "ab":
                key = ((task, pair, event, side.upper()) if arm == "verus"
                       else (task, event, row["variant_" + side]))
                elapsed, timed_out = index[key]
                record["elapsed_" + side] = elapsed
                record["timeout_" + side] = timed_out
            times = [record["elapsed_a"], record["elapsed_b"]]
            if record["timeout_a"] or record["timeout_b"]:
                status = "timeout"
            elif None in times:
                status = "unknown"
            elif max(times) > seconds:
                status = "over_budget"
            else:
                status = "within_budget"
            counts[status] += 1
            rows.append({**record, "status": status})
        summary.append({
            "arm": arm, "budget_seconds": seconds,
            "elapsed_field": "agent_elapsed_seconds",
            "current_config_attempt_limit_seconds": (
                read_json(rocq / "events_complete240/rq2_event_config.json")["agent"]["timeout_seconds"]
                if arm == "rocq" else 300
            ),
            "repairs": len(index),
            "missing_elapsed": sum(t is None for t, _ in index.values()),
            "over_budget_including_timeouts": sum(t is not None and t > seconds for t, _ in index.values()),
            "recorded_timeouts": sum(timeout for _, timeout in index.values()),
            "primary_pairs": sum(counts.values()),
            "pairs_timeout": counts["timeout"], "pairs_over_budget_without_timeout": counts["over_budget"],
            "pairs_unknown": counts["unknown"], "pairs_within_budget": counts["within_budget"],
        })
    return rows, summary
