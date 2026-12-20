from __future__ import annotations

import difflib
import itertools
import math
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofgauge_rocq.analysis.rocq_metrics import count_rocq_metrics
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor


@dataclass(frozen=True)
class ProofVariantView:
    record: dict[str, Any]
    path: Path
    block: str
    normalized_block: str
    metrics: dict[str, int | float]


@dataclass(frozen=True)
class SelectedProofPair:
    task_id: str
    theorem_name: str | None
    left: ProofVariantView
    right: ProofVariantView
    similarity: float
    distance: float
    metric_delta_abs: dict[str, float]

    def to_summary(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "theorem_name": self.theorem_name,
            "variant_ids": [
                self.left.record["variant_id"],
                self.right.record["variant_id"],
            ],
            "paths": [str(self.left.path), str(self.right.path)],
            "similarity": self.similarity,
            "distance": self.distance,
            "metric_delta_abs": self.metric_delta_abs,
            "left_metrics": self.left.metrics,
            "right_metrics": self.right.metrics,
        }


class ProofDiversitySelector:
    def __init__(self, extractor: TheoremBlockExtractor | None = None):
        self._extractor = extractor or TheoremBlockExtractor()

    def select(
        self,
        rq1_payload: dict[str, Any],
        *,
        rq1_base_dir: Path,
        include_identical: bool = False,
        min_distance: float = 0.0,
        top_fraction: float = 1.0,
    ) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
        if top_fraction <= 0 or top_fraction > 1:
            raise ValueError("top_fraction must be in the interval (0, 1].")
        views_by_task = self._successful_unique_views_by_task(
            rq1_payload,
            rq1_base_dir=rq1_base_dir,
        )
        selected_pairs: list[SelectedProofPair] = []
        skipped: list[dict[str, Any]] = []
        for task_id, views in sorted(views_by_task.items()):
            pair = self._max_distance_pair(task_id, views)
            if pair is None:
                skipped.append(
                    {
                        "task_id": task_id,
                        "reason": "fewer than two successful unique variant files",
                        "successful_unique_variants": len(views),
                    }
                )
                continue
            if pair.distance <= 0 and not include_identical:
                skipped.append(
                    {
                        "task_id": task_id,
                        "reason": "all successful variants have identical normalized theorem blocks",
                        "successful_unique_variants": len(views),
                    }
                )
                continue
            if pair.distance < min_distance:
                skipped.append(
                    {
                        "task_id": task_id,
                        "reason": "max proof distance below threshold",
                        "successful_unique_variants": len(views),
                        "max_distance": pair.distance,
                        "min_distance": min_distance,
                    }
                )
                continue
            selected_pairs.append(pair)

        ranked_pairs = sorted(selected_pairs, key=lambda pair: pair.distance, reverse=True)
        keep_count = math.ceil(len(ranked_pairs) * top_fraction)
        selected_pairs = ranked_pairs[:keep_count]
        for pair in ranked_pairs[keep_count:]:
            skipped.append(
                {
                    "task_id": pair.task_id,
                    "reason": "outside selected top proof-distance fraction",
                    "max_distance": pair.distance,
                    "top_fraction": top_fraction,
                }
            )

        selected_records = []
        for pair in selected_pairs:
            selected_records.append(pair.left.record)
            selected_records.append(pair.right.record)

        summary = _selection_summary(
            pairs=selected_pairs,
            skipped=skipped,
            source_variant_count=len(rq1_payload.get("variants", [])),
            source_success_count=sum(
                1
                for item in rq1_payload.get("variants", [])
                if item.get("verifier", {}).get("success") is True
            ),
            task_count=len(views_by_task),
            min_distance=min_distance,
            top_fraction=top_fraction,
        )
        return selected_records, [pair.to_summary() for pair in selected_pairs], summary

    def _successful_unique_views_by_task(
        self,
        rq1_payload: dict[str, Any],
        *,
        rq1_base_dir: Path,
    ) -> dict[str, list[ProofVariantView]]:
        views_by_task: dict[str, list[ProofVariantView]] = {}
        seen_paths: set[Path] = set()
        for item in rq1_payload.get("variants", []):
            if item.get("verifier", {}).get("success") is not True:
                continue
            path = _resolve_record_path(item["path"], rq1_base_dir)
            if path in seen_paths:
                continue
            seen_paths.add(path)
            view = self._view_for_record(item, path)
            views_by_task.setdefault(str(item["task_id"]), []).append(view)
        return views_by_task

    def _view_for_record(self, item: dict[str, Any], path: Path) -> ProofVariantView:
        content = path.read_text()
        theorem_name = item.get("theorem_name")
        block = theorem_block(content, theorem_name, self._extractor)
        return ProofVariantView(
            record=dict(item),
            path=path,
            block=block,
            normalized_block=normalize_proof_block(block),
            metrics=count_rocq_metrics(block),
        )

    def _max_distance_pair(
        self,
        task_id: str,
        views: list[ProofVariantView],
    ) -> SelectedProofPair | None:
        if len(views) < 2:
            return None
        best: SelectedProofPair | None = None
        for left, right in itertools.combinations(views, 2):
            similarity = _similarity(left.normalized_block, right.normalized_block)
            distance = 1.0 - similarity
            candidate = SelectedProofPair(
                task_id=task_id,
                theorem_name=left.record.get("theorem_name"),
                left=left,
                right=right,
                similarity=similarity,
                distance=distance,
                metric_delta_abs=_metric_delta_abs(left.metrics, right.metrics),
            )
            if best is None or candidate.distance > best.distance:
                best = candidate
        return best


def build_filtered_rq1_payload(
    source: dict[str, Any],
    selected_records: list[dict[str, Any]],
    *,
    summary: dict[str, Any],
) -> dict[str, Any]:
    payload = dict(source)
    payload["variants"] = selected_records
    payload["selection_summary"] = summary
    return payload


def _selection_summary(
    *,
    pairs: list[SelectedProofPair],
    skipped: list[dict[str, Any]],
    source_variant_count: int,
    source_success_count: int,
    task_count: int,
    min_distance: float,
    top_fraction: float,
) -> dict[str, Any]:
    distances = [pair.distance for pair in pairs]
    similarities = [pair.similarity for pair in pairs]
    proof_line_deltas = [
        pair.metric_delta_abs.get("proof_lines", 0.0)
        for pair in pairs
    ]
    tactic_deltas = [
        pair.metric_delta_abs.get("tactic_step_count", 0.0)
        for pair in pairs
    ]
    return {
        "selection": "max_pairwise_theorem_block_distance_per_task",
        "min_distance": min_distance,
        "top_fraction": top_fraction,
        "source_variant_count": source_variant_count,
        "source_success_count": source_success_count,
        "source_success_unique_tasks": task_count,
        "selected_task_count": len(pairs),
        "selected_variant_count": 2 * len(pairs),
        "skipped_task_count": len(skipped),
        "skipped_tasks": skipped,
        "distance": _distribution(distances),
        "similarity": _distribution(similarities),
        "proof_line_delta_abs": _distribution(proof_line_deltas),
        "tactic_step_delta_abs": _distribution(tactic_deltas),
    }


def theorem_block(content: str, theorem_name: str | None, extractor: TheoremBlockExtractor) -> str:
    if not theorem_name:
        return content
    try:
        return extractor.find(content, theorem_name).text
    except ValueError:
        return content


def normalize_proof_block(content: str) -> str:
    without_comments = re.sub(r"\(\*.*?\*\)", " ", content, flags=re.DOTALL)
    return " ".join(without_comments.split())


def _similarity(left: str, right: str) -> float:
    return difflib.SequenceMatcher(None, left, right).ratio()


def _metric_delta_abs(
    left: dict[str, int | float],
    right: dict[str, int | float],
) -> dict[str, float]:
    keys = sorted(set(left) | set(right))
    return {
        key: abs(_number(left.get(key)) - _number(right.get(key)))
        for key in keys
    }


def _distribution(values: list[float]) -> dict[str, float | int | None]:
    if not values:
        return {
            "count": 0,
            "mean": None,
            "median": None,
            "min": None,
            "max": None,
        }
    ordered = sorted(values)
    mid = len(ordered) // 2
    if len(ordered) % 2:
        median = ordered[mid]
    else:
        median = (ordered[mid - 1] + ordered[mid]) / 2
    return {
        "count": len(values),
        "mean": sum(values) / len(values),
        "median": median,
        "min": ordered[0],
        "max": ordered[-1],
    }


def _number(value: int | float | None) -> float:
    if isinstance(value, bool):
        return float(int(value))
    if isinstance(value, (int, float)):
        return float(value)
    return 0.0


def _resolve_record_path(path_value: object, base_dir: Path) -> Path:
    path = Path(str(path_value))
    if path.is_absolute():
        return path
    base_relative = (base_dir / path).resolve()
    if base_relative.is_file():
        return base_relative
    cwd_relative = (Path.cwd() / path).resolve()
    if cwd_relative.is_file():
        return cwd_relative
    return base_relative
