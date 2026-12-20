from __future__ import annotations

import argparse
import json
import shutil
import tempfile
from pathlib import Path
from typing import Any

from proofgauge_rocq.core.json_io import read_json, write_json
from proofgauge_rocq.analysis.event_checks import precheck_summary
from proofgauge_rocq.core.models import PipelineConfig
from proofgauge_rocq.pipelines.event_appliers import EventApplierFactory
from proofgauge_rocq.runners.verifier import RocqVerifier


DENIED_PUBLIC_KEYS = {"repair", "proof", "oracle", "solution", "answer", "final"}


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Rocq RQ2 public events and hidden oracles.")
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--max-variants-per-event", default=0, type=int)
    args = parser.parse_args()

    config_path = args.config.resolve()
    manifest_path = args.manifest.resolve() if args.manifest else config_path.with_suffix(".manifest.json")
    raw_config = read_json(config_path)
    manifest = read_json(manifest_path) if manifest_path.is_file() else {}
    config = PipelineConfig.from_dict(raw_config, base_dir=config_path.parent)

    hidden_oracles = {
        key: str(manifest_path.parent / path)
        for key, path in manifest.get("hidden_oracles", {}).items() if path
    }
    public_leaks = _public_event_leaks(raw_config.get("events", []))
    oracle_results = _verify_hidden_oracles(config, hidden_oracles)
    pre_results = _check_pre_repair(config, max_variants_per_event=args.max_variants_per_event)
    precheck = precheck_summary(raw_config["events"], raw_config["variants"], pre_results)

    payload = {
        "config": str(config_path),
        "manifest": str(manifest_path) if manifest_path.is_file() else None,
        "event_count": len(config.events),
        "variant_count": len(config.variants),
        "public_event_oracle_leaks": public_leaks,
        "hidden_oracle_verified": sum(1 for item in oracle_results if item["success"] is True),
        "hidden_oracle_total": len(oracle_results),
        "pre_repair_failed": sum(1 for item in pre_results if item["success"] is False),
        "pre_repair_total": len(pre_results),
        "oracle_results": oracle_results,
        "pre_repair_results": pre_results,
        "event_precheck": precheck,
        "audit_passed": (
            not public_leaks
            and all(item["success"] is True for item in oracle_results)
            and precheck["passed"]
        ),
    }
    write_json(args.output.resolve(), payload)
    print(
        json.dumps(
            {
                "audit_passed": payload["audit_passed"],
                "events": payload["event_count"],
                "variants": payload["variant_count"],
                "public_leaks": len(public_leaks),
                "hidden_oracle_verified": f"{payload['hidden_oracle_verified']}/{payload['hidden_oracle_total']}",
                "pre_repair_failed": f"{payload['pre_repair_failed']}/{payload['pre_repair_total']}",
            },
            indent=2,
        )
    )


def _public_event_leaks(events: list[dict[str, Any]]) -> list[dict[str, str]]:
    leaks = []
    for event in events:
        for path in _oracle_like_keys(event):
            leaks.append({"event_id": str(event.get("event_id", "")), "path": path})
    return leaks


def _oracle_like_keys(value: Any, prefix: str = "") -> list[str]:
    found: list[str] = []
    if isinstance(value, dict):
        for key, nested in value.items():
            path = f"{prefix}.{key}" if prefix else str(key)
            if str(key).lower() in DENIED_PUBLIC_KEYS:
                found.append(path)
            found.extend(_oracle_like_keys(nested, path))
    elif isinstance(value, list):
        for index, nested in enumerate(value):
            found.extend(_oracle_like_keys(nested, f"{prefix}[{index}]"))
    return found


def _verify_hidden_oracles(
    config: PipelineConfig,
    hidden_oracles: dict[str, str],
) -> list[dict[str, object]]:
    results = []
    with tempfile.TemporaryDirectory() as temp_dir:
        temp_root = Path(temp_dir)
        for event in config.events:
            variant = _first_variant_for_event(config, event.task_id)
            oracle_path = Path(hidden_oracles.get(event.event_id, ""))
            if not oracle_path.is_file():
                results.append(
                    {
                        "event_id": event.event_id,
                        "success": False,
                        "stderr": "hidden oracle file missing",
                    }
                )
                continue
            trial_dir = temp_root / event.event_id
            trial_dir.mkdir()
            _copy_dependencies(config, variant, trial_dir)
            target = trial_dir / "oracle.v"
            shutil.copy2(oracle_path, target)
            result = _verify_file(config, variant, trial_dir, target)
            results.append(
                {
                    "event_id": event.event_id,
                    "success": result.success,
                    "stderr": result.stderr,
                }
            )
    return results


def _check_pre_repair(
    config: PipelineConfig,
    *,
    max_variants_per_event: int,
) -> list[dict[str, object]]:
    applier = EventApplierFactory()
    results = []
    with tempfile.TemporaryDirectory() as temp_dir:
        temp_root = Path(temp_dir)
        for event in config.events:
            variants = [variant for variant in config.variants if variant.task_id == event.task_id]
            if max_variants_per_event:
                variants = variants[:max_variants_per_event]
            for variant in variants:
                trial_dir = temp_root / f"{event.event_id}__{variant.variant_id}"
                trial_dir.mkdir()
                _copy_dependencies(config, variant, trial_dir)
                changed = applier.create(event.edit.kind).apply(variant.path.read_text(), event)
                target = trial_dir / "changed.v"
                target.write_text(changed)
                result = _verify_file(config, variant, trial_dir, target)
                results.append(
                    {
                        "event_id": event.event_id,
                        "task_id": variant.task_id,
                        "variant_id": variant.variant_id,
                        "success": result.success,
                        "stderr": result.stderr,
                    }
                )
    return results


def _first_variant_for_event(config: PipelineConfig, task_id: str):
    for variant in config.variants:
        if variant.task_id == task_id:
            return variant
    raise ValueError(f"No variant for task_id {task_id}")


def _copy_dependencies(config: PipelineConfig, variant, trial_dir: Path) -> None:
    for dependency in variant.compile_before or config.project.compile_before:
        destination = trial_dir / dependency
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(config.project.root / dependency, destination)


def _verify_file(config: PipelineConfig, variant, trial_dir: Path, target: Path):
    project = type(config.project)(
        root=trial_dir,
        coqc_args=config.project.coqc_args,
        compile_before=variant.compile_before or config.project.compile_before,
        timeout_seconds=config.project.timeout_seconds,
    )
    verifier = RocqVerifier(project)
    for dep_result in verifier.compile_dependencies():
        if dep_result.success is not True:
            return dep_result
    return verifier.verify_relative(target.relative_to(trial_dir))


if __name__ == "__main__":
    main()
