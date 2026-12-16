from __future__ import annotations

import csv
import difflib
import itertools
import math
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics
from proofgauge_rocq.core.json_io import read_json, write_json
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor


MAIN_LABEL_STRATEGY = "survival_aware_proof_adaptation"
REPAIR_REQUIRED_LABEL_STRATEGY = "repair_required_proof_adaptation"
AGENT_EFFORT_LABEL_STRATEGY = "agent_effort"
LABEL_STRATEGIES = (
    MAIN_LABEL_STRATEGY,
    REPAIR_REQUIRED_LABEL_STRATEGY,
    AGENT_EFFORT_LABEL_STRATEGY,
)


@dataclass(frozen=True)
class LabelAnalysisConfig:
    config_path: Path
    repair_results_path: Path
    output_dir: Path
    audit_path: Path | None = None
    tag: str = "rocq_rq2"


class RocqRQ2LabelAnalyzer:
    def __init__(self, extractor: TheoremBlockExtractor | None = None):
        self._extractor = extractor or TheoremBlockExtractor()

    def analyze(self, config: LabelAnalysisConfig) -> dict[str, Any]:
        raw_config = read_json(config.config_path.resolve())
        repairs_payload = read_json(config.repair_results_path.resolve())
        audit = (
            read_json(config.audit_path.resolve())
            if config.audit_path and config.audit_path.is_file()
            else {}
        )
        variants = {
            (str(item["task_id"]), str(item["variant_id"])): item
            for item in raw_config.get("variants", [])
        }
        events = {
            str(item["event_id"]): item
            for item in raw_config.get("events", [])
        }
        roots = _path_roots(config.config_path, config.repair_results_path)
        trial_rows = [
            self._trial_row(
                repair,
                variant=variants.get((str(repair["task_id"]), str(repair["variant_id"]))),
                event=events.get(str(repair["event_id"])),
                roots=roots,
            )
            for repair in repairs_payload.get("repairs", [])
        ]
        groups = _groups_by_task_event(trial_rows)
        strategy_payloads = {
            strategy: self._strategy_payload(
                groups,
                strategy=strategy,
            )
            for strategy in LABEL_STRATEGIES
        }
        summary = _summary(
            raw_config=raw_config,
            repairs_payload=repairs_payload,
            audit=audit,
            trial_rows=trial_rows,
            groups=groups,
            strategy_payloads=strategy_payloads,
        )
        return {
            "source": {
                "config": str(config.config_path.resolve()),
                "repair_results": str(config.repair_results_path.resolve()),
                "audit": str(config.audit_path.resolve()) if config.audit_path else None,
            },
            "summary": summary,
            "trial_rows": trial_rows,
            "strategies": strategy_payloads,
        }

    def write_outputs(self, analysis: dict[str, Any], output_dir: Path, *, tag: str) -> dict[str, str]:
        output_dir.mkdir(parents=True, exist_ok=True)
        json_path = output_dir / f"rocq_rq2_label_analysis.{tag}.json"
        report_path = output_dir / f"rocq_rq2_label_analysis.{tag}.md"
        write_json(json_path, analysis)
        report_path.write_text(_render_report(analysis), encoding="utf-8")

        outputs = {
            "json": str(json_path),
            "report": str(report_path),
        }
        for strategy, payload in analysis["strategies"].items():
            rows = payload["strict_rows"]
            csv_path = output_dir / f"rocq_rq2_{strategy}.{tag}.csv"
            _write_csv(csv_path, rows)
            outputs[f"{strategy}_csv"] = str(csv_path)
        return outputs

    def _trial_row(
        self,
        repair: dict[str, Any],
        *,
        variant: dict[str, Any] | None,
        event: dict[str, Any] | None,
        roots: list[Path],
    ) -> dict[str, Any]:
        event = event or {}
        theorem_name = str(
            event.get("edit", {}).get("theorem_name")
            or variant.get("theorem_name") if variant else ""
        )
        changed_path = _resolve_path(repair.get("changed_path"), roots)
        repaired_path = _resolve_path(repair.get("repaired_path"), roots)
        variant_path = _resolve_path(variant.get("path") if variant else None, roots)
        changed = _read_text(changed_path)
        repaired = _read_text(repaired_path)
        original = _read_text(variant_path)
        changed_block = _target_block(self._extractor, changed, theorem_name)
        repaired_block = _target_block(self._extractor, repaired, theorem_name)
        original_block = _target_block(self._extractor, original, theorem_name)
        proof_diff = _diff_stats(
            _proof_body(changed_block),
            _proof_body(repaired_block),
        )
        block_diff = _diff_stats(changed_block, repaired_block)
        raw_diff = _diff_stats(changed, repaired)
        input_features = _input_features(
            original_block,
            event=event,
            theorem_name=theorem_name,
        )
        metrics = repair.get("repair_metrics", {})
        pre = repair.get("pre_repair", {})
        post = repair.get("post_repair", {})
        return {
            "task_id": repair.get("task_id"),
            "event_id": repair.get("event_id"),
            "variant_id": repair.get("variant_id"),
            "event_type": event.get("change_type", "unknown"),
            "theorem_name": theorem_name,
            "changed_path": str(changed_path) if changed_path else None,
            "repaired_path": str(repaired_path) if repaired_path else None,
            "variant_path": str(variant_path) if variant_path else None,
            "pre_repair_success": pre.get("success"),
            "post_repair_success": post.get("success"),
            "consistent_verified": bool(metrics.get("consistent_verified")),
            "unsound_escape_count": metrics.get("unsound_escape_count"),
            "raw_repair_changed_lines": raw_diff["changed_lines"],
            "raw_repair_hunks": raw_diff["hunks"],
            "target_block_changed_lines": block_diff["changed_lines"],
            "target_block_hunks": block_diff["hunks"],
            "proof_adaptation_lines": proof_diff["changed_lines"],
            "proof_adaptation_hunks": proof_diff["hunks"],
            "proof_adaptation_added_lines": proof_diff["added_lines"],
            "proof_adaptation_removed_lines": proof_diff["removed_lines"],
            "agent_effort_score": metrics.get("repair_effort_score"),
            "agent_elapsed_seconds": metrics.get("agent_elapsed_seconds"),
            "agent_tokens_used": metrics.get("agent_tokens_used"),
            "repair_metrics": metrics,
            "input_features": input_features,
        }

    def _strategy_payload(
        self,
        groups: dict[tuple[str, str], list[dict[str, Any]]],
        *,
        strategy: str,
    ) -> dict[str, Any]:
        labels = []
        for (task_id, event_id), sides in sorted(groups.items()):
            if len(sides) < 2:
                labels.append(_unlabeled(task_id, event_id, sides, "missing_second_variant"))
                continue
            ordered = sorted(sides, key=lambda item: str(item["variant_id"]))
            if len({item["variant_id"] for item in ordered}) != len(ordered):
                raise ValueError(f"Repeated variant ID for {task_id}/{event_id}")
            for left, right in itertools.combinations(ordered, 2):
                labels.append(_pair_label(left, right, strategy=strategy))

        strict_rows = [
            item for item in labels if item.get("label") in {"A", "B"}
        ]
        return {
            "summary": _strategy_summary(labels, strict_rows),
            "labels": labels,
            "strict_rows": strict_rows,
        }


def _pair_label(left: dict[str, Any], right: dict[str, Any], *, strategy: str) -> dict[str, Any]:
    left_score = _score(left, strategy)
    right_score = _score(right, strategy)
    reason = None
    if left_score is None or right_score is None:
        label = "unlabeled"
        reason = "missing_or_ineligible_score"
    elif left_score < right_score:
        label = "A"
    elif right_score < left_score:
        label = "B"
    else:
        label = "tie"
        reason = "equal_score"

    row: dict[str, Any] = {
        "task_id": left["task_id"],
        "event_id": left["event_id"],
        "event_type": left["event_type"],
        "label_strategy": strategy,
        "variant_a": left["variant_id"],
        "variant_b": right["variant_id"],
        "label": label,
        "label_a_better": 1 if label == "A" else 0,
        "label_score_a": left_score,
        "label_score_b": right_score,
        "label_score_gap": (
            abs(left_score - right_score)
            if left_score is not None and right_score is not None
            else None
        ),
        "relative_label_gap": (
            _relative_gap(left_score, right_score)
            if left_score is not None and right_score is not None
            else None
        ),
        "drop_reason": reason,
        "pre_repair_success_a": left["pre_repair_success"],
        "pre_repair_success_b": right["pre_repair_success"],
        "consistent_verified_a": left["consistent_verified"],
        "consistent_verified_b": right["consistent_verified"],
        "proof_adaptation_lines_a": left["proof_adaptation_lines"],
        "proof_adaptation_lines_b": right["proof_adaptation_lines"],
        "agent_effort_score_a": left["agent_effort_score"],
        "agent_effort_score_b": right["agent_effort_score"],
    }
    feature_names = sorted(set(left["input_features"]) | set(right["input_features"]))
    for name in feature_names:
        row[f"delta_{name}"] = _number(left["input_features"].get(name)) - _number(
            right["input_features"].get(name)
        )
    return row


def _score(row: dict[str, Any], strategy: str) -> float | None:
    if not row["consistent_verified"]:
        return None
    if strategy == MAIN_LABEL_STRATEGY:
        if row["pre_repair_success"] is True:
            return 0.0
        return _number_or_none(row["proof_adaptation_lines"])
    if strategy == REPAIR_REQUIRED_LABEL_STRATEGY:
        if row["pre_repair_success"] is not False:
            return None
        return _number_or_none(row["proof_adaptation_lines"])
    if strategy == AGENT_EFFORT_LABEL_STRATEGY:
        return _number_or_none(row["agent_effort_score"])
    raise ValueError(f"Unknown label strategy: {strategy}")


def _input_features(
    content: str,
    *,
    event: dict[str, Any],
    theorem_name: str,
) -> dict[str, float]:
    metrics = {
        key: float(value)
        for key, value in count_rocq_metrics(content).items()
        if isinstance(value, (int, float))
    }
    changed_symbols = [
        str(item)
        for item in event.get("changed_symbols", [])
        if str(item)
    ]
    statement = str(event.get("edit", {}).get("statement") or "")
    proof = _proof_body(content)
    statement_tokens = _tokens(statement)
    proof_tokens = _tokens(proof)
    metrics.update(
        {
            "changed_symbol_in_proof_count": float(
                sum(_token_count(proof, symbol) for symbol in changed_symbols)
            ),
            "changed_symbol_in_statement_count": float(
                sum(_token_count(statement, symbol) for symbol in changed_symbols)
            ),
            "theorem_name_in_proof_count": float(_token_count(proof, theorem_name)),
            "event_statement_token_overlap_count": float(len(statement_tokens & proof_tokens)),
            "event_statement_token_coverage": (
                float(len(statement_tokens & proof_tokens)) / len(statement_tokens)
                if statement_tokens else 0.0
            ),
            "proof_token_count": float(
                len(
                    re.findall(
                        r"[A-Za-z_][A-Za-z0-9_']*|::|==>|<=|>=|!=|&&|\|\||[{}()[\].,;:+\-*/=<>&|!]",
                        proof,
                    )
                )
            ),
            "proof_unique_token_count": float(len(proof_tokens)),
            "proof_semicolon_count": float(proof.count(";")),
            "proof_bullet_count": float(len(re.findall(r"(?m)^\s*[-+*]\s+", proof))),
        }
    )
    return metrics


def _summary(
    *,
    raw_config: dict[str, Any],
    repairs_payload: dict[str, Any],
    audit: dict[str, Any],
    trial_rows: list[dict[str, Any]],
    groups: dict[tuple[str, str], list[dict[str, Any]]],
    strategy_payloads: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    repair_count = len(repairs_payload.get("repairs", []))
    event_types = Counter(str(row["event_type"]) for row in trial_rows)
    grouped_values = [pair for sides in groups.values() for pair in itertools.combinations(sides, 2)]
    return {
        "dataset_id": raw_config.get("dataset_id"),
        "events": len(raw_config.get("events", [])),
        "variants": len(raw_config.get("variants", [])),
        "event_tasks": len({event.get("task_id") for event in raw_config.get("events", [])}),
        "repair_rows": repair_count,
        "trial_rows": len(trial_rows),
        "pair_event_groups": len(grouped_values),
        "trial_event_type_counts": dict(sorted(event_types.items())),
        "pre_repair_failed": sum(1 for row in trial_rows if row["pre_repair_success"] is False),
        "pre_repair_passed": sum(1 for row in trial_rows if row["pre_repair_success"] is True),
        "post_repair_success": sum(1 for row in trial_rows if row["post_repair_success"] is True),
        "consistent_verified": sum(1 for row in trial_rows if row["consistent_verified"]),
        "both_pre_failed_groups": sum(
            1 for sides in grouped_values if all(s["pre_repair_success"] is False for s in sides)
        ),
        "any_pre_passed_groups": sum(
            1 for sides in grouped_values if any(s["pre_repair_success"] is True for s in sides)
        ),
        "both_consistent_groups": sum(
            1 for sides in grouped_values if all(s["consistent_verified"] for s in sides)
        ),
        "audit": _audit_summary(audit),
        "label_strategies": {
            name: payload["summary"]
            for name, payload in strategy_payloads.items()
        },
    }


def _strategy_summary(
    labels: list[dict[str, Any]],
    strict_rows: list[dict[str, Any]],
) -> dict[str, Any]:
    label_counts = Counter(str(row["label"]) for row in labels)
    event_type_counts = Counter(str(row["event_type"]) for row in strict_rows)
    gaps = [
        float(row["label_score_gap"])
        for row in strict_rows
        if isinstance(row.get("label_score_gap"), (int, float))
    ]
    relative_gaps = [
        float(row["relative_label_gap"])
        for row in strict_rows
        if isinstance(row.get("relative_label_gap"), (int, float))
    ]
    return {
        "all_pair_event_groups": len(labels),
        "strict_non_tie_rows": len(strict_rows),
        "tasks": len({row["task_id"] for row in strict_rows}),
        "events": len({row["event_id"] for row in strict_rows}),
        "label_counts": dict(sorted(label_counts.items())),
        "event_type_counts": dict(sorted(event_type_counts.items())),
        "label_score_gap": _distribution(gaps),
        "relative_label_gap": _distribution(relative_gaps),
    }


def _unlabeled(
    task_id: str,
    event_id: str,
    sides: list[dict[str, Any]],
    reason: str,
) -> dict[str, Any]:
    return {
        "task_id": task_id,
        "event_id": event_id,
        "event_type": sides[0]["event_type"] if sides else "unknown",
        "label": "unlabeled",
        "drop_reason": reason,
    }


def _groups_by_task_event(rows: list[dict[str, Any]]) -> dict[tuple[str, str], list[dict[str, Any]]]:
    groups: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        groups[(str(row["task_id"]), str(row["event_id"]))].append(row)
    return groups


def _diff_stats(before: str, after: str) -> dict[str, int]:
    diff = list(difflib.unified_diff(before.splitlines(), after.splitlines(), lineterm=""))
    changed = [
        line
        for line in diff
        if (line.startswith("+") or line.startswith("-"))
        and not line.startswith("+++")
        and not line.startswith("---")
    ]
    return {
        "changed_lines": len(changed),
        "added_lines": sum(1 for line in changed if line.startswith("+")),
        "removed_lines": sum(1 for line in changed if line.startswith("-")),
        "hunks": sum(1 for line in diff if line.startswith("@@")),
    }


def _target_block(extractor: TheoremBlockExtractor, content: str, theorem_name: str) -> str:
    if not content:
        return ""
    try:
        return extractor.find(content, theorem_name).text
    except ValueError:
        return content


def _proof_body(block: str) -> str:
    lines = block.splitlines()
    start = 0
    for index, line in enumerate(lines):
        if re.match(r"^\s*Proof\b", line):
            # Handle single-line `Proof. ... Qed.` / `Proof. Admitted.`
            inline = re.sub(r"^\s*Proof(?:\s+with\b[^.]*)?\.\s*", "", line)
            end_match = re.search(r"(?:^|\s)(?:Qed|Defined|Admitted)\.(?:\s|$)", inline)
            if end_match:
                return inline[: end_match.start()].strip()
            start = index + 1
            break
    end = len(lines)
    for index in range(len(lines) - 1, -1, -1):
        if re.search(r"(?:^|\s)(?:Qed|Defined|Admitted)\.(?:\s|$)", lines[index]):
            end = index
            break
    return "\n".join(lines[start:end]).strip()


def _tokens(text: str) -> set[str]:
    return {
        token
        for token in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", text)
        if len(token) > 1
    }


def _token_count(text: str, token: str) -> int:
    if not token:
        return 0
    return len(re.findall(rf"\b{re.escape(token)}\b", text))


def _relative_gap(left: float, right: float) -> float:
    return abs(left - right) / max(abs(left), abs(right), 1e-9)


def _number(value: Any) -> float:
    if isinstance(value, bool):
        return float(int(value))
    if isinstance(value, (int, float)):
        number = float(value)
        return 0.0 if math.isnan(number) or math.isinf(number) else number
    return 0.0


def _number_or_none(value: Any) -> float | None:
    if isinstance(value, bool):
        return float(int(value))
    if isinstance(value, (int, float)):
        number = float(value)
        return None if math.isnan(number) or math.isinf(number) else number
    return None


def _distribution(values: list[float]) -> dict[str, float | int | None]:
    if not values:
        return {"count": 0, "mean": None, "median": None, "min": None, "max": None}
    ordered = sorted(values)
    mid = len(ordered) // 2
    median = ordered[mid] if len(ordered) % 2 else (ordered[mid - 1] + ordered[mid]) / 2
    return {
        "count": len(values),
        "mean": sum(values) / len(values),
        "median": median,
        "min": ordered[0],
        "max": ordered[-1],
    }


def _audit_summary(audit: dict[str, Any]) -> dict[str, Any]:
    if not audit:
        return {}
    return {
        "audit_passed": audit.get("audit_passed"),
        "event_count": audit.get("event_count"),
        "variant_count": audit.get("variant_count"),
        "public_event_oracle_leaks": len(audit.get("public_event_oracle_leaks", [])),
        "hidden_oracle_verified": audit.get("hidden_oracle_verified"),
        "hidden_oracle_total": audit.get("hidden_oracle_total"),
        "pre_repair_failed": audit.get("pre_repair_failed"),
        "pre_repair_total": audit.get("pre_repair_total"),
    }


def _path_roots(config_path: Path, repair_results_path: Path) -> list[Path]:
    roots = [Path.cwd()]
    for path in (config_path.resolve(), repair_results_path.resolve()):
        roots.append(path.parent)
        roots.extend(path.parents)
    result = []
    for root in roots:
        resolved = root.resolve()
        if resolved not in result:
            result.append(resolved)
    return result


def _resolve_path(value: Any, roots: list[Path]) -> Path | None:
    if not value:
        return None
    path = Path(str(value))
    if path.is_absolute():
        return path
    for root in roots:
        candidate = (root / path).resolve()
        if candidate.is_file():
            return candidate
    return (roots[0] / path).resolve()


def _read_text(path: Path | None) -> str:
    return path.read_text() if path and path.is_file() else ""


def _write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = sorted({key for row in rows for key in row})
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        for row in rows:
            writer.writerow(row)


def _render_report(analysis: dict[str, Any]) -> str:
    summary = analysis["summary"]
    lines = [
        "# Rocq RQ2 Label Analysis\n",
        "\n",
        f"- dataset: `{summary.get('dataset_id')}`\n",
        f"- events: {summary['events']}\n",
        f"- event tasks: {summary['event_tasks']}\n",
        f"- repair rows: {summary['repair_rows']}\n",
        f"- pair/event groups: {summary['pair_event_groups']}\n",
        f"- consistent verified repairs: {summary['consistent_verified']}\n",
        f"- pre-repair failed/passed: {summary['pre_repair_failed']}/{summary['pre_repair_passed']}\n",
        "\n",
        "## Strategies\n",
        "\n",
        "| strategy | strict rows | tasks | events | labels | event types |\n",
        "|---|---:|---:|---:|---|---|\n",
    ]
    for strategy, payload in summary["label_strategies"].items():
        lines.append(
            "| {strategy} | {rows} | {tasks} | {events} | {labels} | {types} |\n".format(
                strategy=strategy,
                rows=payload["strict_non_tie_rows"],
                tasks=payload["tasks"],
                events=payload["events"],
                labels=payload["label_counts"],
                types=payload["event_type_counts"],
            )
        )
    return "".join(lines)
