from __future__ import annotations

from .models import PipelineConfig


def validate_pipeline_inputs(config: PipelineConfig, stage: str) -> None:
    if stage not in {"rq1-agent", "rq1", "rq2"}:
        raise ValueError(f"Unknown Rocq stage: {stage}")
    items = config.agent_tasks if stage == "rq1-agent" else config.variants
    section = "agent_tasks" if stage == "rq1-agent" else "variants"
    if not items:
        hint = (
            "Prepare the source projects first."
            if stage == "rq1-agent"
            else "Generate proof variants with run_rq1_agent.py first."
        )
        raise ValueError(f"{stage} requires non-empty {section}. {hint}")
    if stage == "rq2":
        if not config.events:
            raise ValueError(
                "rq2 requires non-empty events. Run prepare_rq2_agent_events_from_rq1.py first."
            )
        tasks = {item.task_id for item in items}
        unmatched = [event.event_id for event in config.events if event.task_id not in tasks]
        if unmatched:
            raise ValueError(f"RQ2 events have no matching proof variants: {unmatched[:3]}")
    if not config.project.root.is_dir():
        raise ValueError(f"Missing Rocq project workspace: {config.project.root}")
    required = set(config.project.root / path for path in config.project.compile_before)
    for item in items:
        required.add(item.path)
        dependencies = (
            item.compile_before if item.compile_before is not None else config.project.compile_before
        )
        required.update(config.project.root / path for path in dependencies)
    if stage == "rq2":
        for event in config.events:
            for path in (event.edit.changed_task_path, event.edit.patch_path):
                if path is not None:
                    required.add(path)
    missing = sorted(str(path) for path in required if not path.is_file())
    if missing:
        raise ValueError(f"Missing Rocq input files ({len(missing)}): {', '.join(missing[:3])}")
