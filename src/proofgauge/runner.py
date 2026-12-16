from __future__ import annotations

import json
import os
import subprocess
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Any

from .config import AgentSpec, ProofGaugeConfig, StageSpec, _default_agent_model, _default_agent_label


class ProofGaugeRunner:
    def __init__(self, repo_root: Path) -> None:
        self.repo_root = repo_root.resolve()

    def run(
        self, config: ProofGaugeConfig, *, dry_run: bool = False, stage_id: str | None = None
    ) -> None:
        selected = [stage for stage in config.stages if stage.enabled]
        if stage_id:
            selected = [stage for stage in selected if stage.id == stage_id]
            if not selected:
                raise SystemExit(f"No enabled stage named `{stage_id}`.")
        if not selected:
            raise SystemExit("No enabled stages. Enable a stage in the YAML configuration.")

        effective_dry_run = dry_run or config.dry_run
        config.output_dir.mkdir(parents=True, exist_ok=True)
        self._write_run_manifest(config, selected, dry_run=effective_dry_run)
        for stage in selected:
            command, cwd = self._stage_command(
                stage, config.agent, config.output_dir, dry_run=effective_dry_run
            )
            print(f"\n== {stage.id} ({stage.ecosystem}:{stage.command}) ==", flush=True)
            print("+ " + " ".join(command), flush=True)
            if effective_dry_run:
                continue
            subprocess.run(command, cwd=cwd, env=self._env(), check=True)

    def _stage_command(
        self,
        stage: StageSpec,
        agent: AgentSpec,
        output_dir: Path,
        *,
        dry_run: bool = False,
    ) -> tuple[list[str], Path]:
        ecosystem = stage.ecosystem.lower()
        command = stage.command.lower()
        options = stage.options

        if ecosystem in {"paper", "analysis"}:
            if command in {"verify-results", "verify-paper-results"}:
                args = [sys.executable, "-m", "proofgauge.cli", "verify-paper-results"]
                if options.get("json_output", False):
                    args.append("--json-output")
                return args, self.repo_root
            if command in {"feature-views", "build-feature-views"}:
                args = [sys.executable, "tools/paper/build_feature_views.py"]
                verus_dataset = options.get("verus_dataset")
                rocq_dataset = options.get("rocq_dataset")
                rocq_label_analysis = options.get("rocq_label_analysis")
                self._extend(
                    args,
                    "--verus-dataset",
                    self._repo_path(verus_dataset) if verus_dataset else None,
                )
                self._extend(
                    args,
                    "--rocq-dataset",
                    self._repo_path(rocq_dataset) if rocq_dataset else None,
                )
                self._extend(
                    args,
                    "--rocq-label-analysis",
                    self._repo_path(rocq_label_analysis) if rocq_label_analysis else None,
                )
                self._extend(
                    args,
                    "--output-dir",
                    self._repo_output_path(options.get("output_dir", output_dir / stage.id)),
                )
                self._extend(args, "--max-rows", options.get("max_rows"))
                return args, self.repo_root

        if ecosystem == "verus":
            root = self._engine_root("verus")
            agent_type = self._verus_agent_type(options.get("agent", agent.type))
            override = agent_type != self._verus_agent_type(agent.type)
            model = options.get("model", _default_agent_model(agent_type) if override else agent.model)
            effort = options.get("reasoning_effort", agent.reasoning_effort or "high")
            label = options.get("label", _default_agent_label(agent_type, model) if override else agent.label)
            if command == "smoke":
                args = [sys.executable, "scripts/run_verusage_smoke.py"]
                self._extend(args, "--source-dataset", options.get("source_dataset"))
                self._extend(args, "--smoke-dataset", options.get("smoke_dataset"))
                self._extend(
                    args,
                    "--output-dir",
                    self._repo_output_path(options.get("output_dir", output_dir / stage.id)),
                )
                self._extend(args, "--samples", options.get("samples"))
                self._extend(args, "--parallel", options.get("parallel"))
                self._extend(args, "--task-timeout", options.get("task_timeout"))
                self._extend(args, "--event-timeout", options.get("event_timeout"))
                self._extend(args, "--repair-timeout", options.get("repair_timeout"))
                self._extend(args, "--verus-timeout", options.get("verus_timeout"))
                args.extend(["--agent", agent_type])
                self._extend(args, "--model", model)
                if agent_type == "codex-cli":
                    self._extend(args, "--reasoning-effort", effort)
                args.extend(["--output-model-label", str(label)])
                return args, root
            if command == "paper":
                args = [sys.executable, "scripts/run_verusage_full_849_dataset.py"]
                self._extend(args, "--stage", options.get("stage", "all"))
                self._extend(args, "--dataset-dir", options.get("dataset_dir"))
                if options.get("source_root"):
                    args.extend(["--source-root", self._repo_path(options["source_root"])])
                self._extend(
                    args,
                    "--output-root",
                    self._repo_output_path(options.get("output_root", output_dir / stage.id)),
                )
                self._extend(args, "--samples", options.get("samples"))
                self._extend(args, "--candidate-budget", options.get("candidate_budget"))
                self._extend(args, "--completion-task-limit", options.get("completion_task_limit"))
                self._extend(args, "--min-unique-verified", options.get("min_unique_verified"))
                self._extend(args, "--max-pairs-per-task", options.get("max_pairs_per_task"))
                self._extend(args, "--events-per-task", options.get("events_per_task"))
                self._extend(args, "--rq1-parallel", options.get("rq1_parallel"))
                self._extend(args, "--rq2-parallel", options.get("rq2_parallel"))
                self._extend(args, "--task-timeout", options.get("task_timeout"))
                self._extend(args, "--event-timeout", options.get("event_timeout"))
                self._extend(args, "--repair-timeout", options.get("repair_timeout"))
                self._extend(args, "--verus-timeout", options.get("verus_timeout"))
                args.extend(["--agent", agent_type])
                self._extend(args, "--model", model)
                if agent_type == "codex-cli":
                    self._extend(args, "--reasoning-effort", effort)
                args.extend(["--output-model-label", str(label)])
                if options.get("dry_run", False):
                    args.append("--dry-run")
                return args, root
            if command == "repair":
                args = [
                    sys.executable,
                    "-m",
                    "proofgauge_verus.cli.main",
                    "maintainability",
                    "rq2-repair-events",
                ]
                self._extend(args, "--pairs-dir", self._repo_path(options["pairs_dir"]))
                self._extend(args, "--events-dir", self._repo_path(options["events_dir"]))
                self._extend(
                    args,
                    "--output-dir",
                    self._repo_output_path(options.get("output_dir", output_dir / stage.id)),
                )
                args.extend(["--agent", agent_type])
                self._extend(args, "--model", model)
                if agent_type == "codex-cli":
                    self._extend(args, "--reasoning-effort", effort)
                self._extend(args, "--task-timeout", options.get("repair_timeout", options.get("task_timeout", 300)))
                self._extend(args, "--verus-timeout", options.get("verus_timeout"))
                self._extend(args, "--pair-limit", options.get("pair_limit"))
                self._extend(args, "--event-limit", options.get("event_limit"))
                self._extend(args, "--trial-limit", options.get("trial_limit"))
                self._extend(args, "--parallel", options.get("parallel"))
                if options.get("expose_oracle", False):
                    args.append("--expose-oracle")
                if options.get("overwrite", False):
                    args.append("--overwrite")
                return args, root

        if ecosystem == "rocq":
            root = self._engine_root("rocq")
            if command == "smoke":
                return [
                    sys.executable, "scripts/run_smoke.py", "--output-dir",
                    self._repo_output_path(options.get("output_dir", output_dir / stage.id)),
                ], root
            if command in {"rq1", "rq1-agent", "rq2", "rq2-events"}:
                scripts = {
                    "rq1": "run_rq1.py",
                    "rq1-agent": "run_rq1_agent.py",
                    "rq2": "run_rq2.py",
                    "rq2-events": "prepare_rq2_agent_events_from_rq1.py",
                }
                args = [sys.executable, f"scripts/{scripts[command]}"]
                config_path = self._rocq_config_path(stage, agent, output_dir, dry_run=dry_run)
                if command == "rq2-events":
                    args.extend(["--base-config", str(config_path)])
                    args.extend(["--rq1-json", str(self.repo_root / options["rq1_json"])])
                    args.extend([
                        "--output-config",
                        self._repo_output_path(options.get(
                            "output_config", output_dir / stage.id / "rq2_event_config.json"
                        )),
                    ])
                    self._extend(args, "--events-per-task", options.get("events_per_task"))
                    self._extend(args, "--target-complete-tasks", options.get("target_complete_tasks"))
                    self._extend(args, "--completion-rounds", options.get("completion_rounds"))
                else:
                    args.extend(["--config", str(config_path)])
                    args.extend([
                        "--output", self._repo_output_path(options.get("output", output_dir / stage.id))
                    ])
                if command != "rq1":
                    self._extend(args, "--workers", options.get("workers"))
                if command == "rq1-agent":
                    self._extend(args, "--samples", options.get("samples"))
                    if options.get("resume_existing", False):
                        args.append("--resume-existing")
                return args, root

        raise SystemExit(f"Unsupported stage `{stage.id}`: {stage.ecosystem}:{stage.command}")

    def _engine_root(self, name: str) -> Path:
        root = self.repo_root / "engines" / name
        if not root.is_dir():
            raise SystemExit(f"Missing {name} engine at {root}")
        return root

    def _env(self) -> dict[str, str]:
        env = os.environ.copy()
        paths = [
            self.repo_root / "src",
            self.repo_root / "engines" / "verus" / "src",
            self.repo_root / "engines" / "rocq" / "src",
        ]
        existing = [part for part in env.get("PYTHONPATH", "").split(os.pathsep) if part]
        wanted = [str(path) for path in paths if path.is_dir()]
        env["PYTHONPATH"] = os.pathsep.join([*wanted, *existing])
        return env

    def _write_run_manifest(
        self,
        config: ProofGaugeConfig,
        selected: list[StageSpec],
        *,
        dry_run: bool,
    ) -> None:
        payload: dict[str, Any] = {
            "name": config.name,
            "dry_run": dry_run,
            "agent": asdict(config.agent),
            "stages": [asdict(stage) for stage in selected],
        }
        path = config.output_dir / "proofgauge_run_manifest.json"
        path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    @staticmethod
    def _extend(args: list[str], flag: str, value: Any) -> None:
        if value is not None:
            args.extend([flag, str(value)])

    @staticmethod
    def _optional_int(value: Any) -> int | None:
        return int(value) if value is not None else None

    def _repo_path(self, value: Any) -> str:
        path = Path(str(value))
        if path.is_absolute():
            return str(path)
        candidate = self.repo_root / path
        return str(candidate if candidate.exists() else path)

    def _repo_output_path(self, value: Any) -> str:
        path = Path(str(value))
        return str(path if path.is_absolute() else self.repo_root / path)

    def _rocq_config_path(
        self, stage: StageSpec, agent: AgentSpec, output_dir: Path, *, dry_run: bool = False
    ) -> Path:
        generated = output_dir / f"{stage.id}.rocq-config.json"
        if dry_run:
            return generated
        options = stage.options
        base_path = self.repo_root / str(options["config"])
        if not base_path.is_file():
            raise SystemExit(
                f"Missing Rocq input config: {base_path}. "
                "Run the input preparation or preceding generation stage first (see README)."
            )
        payload = json.loads(base_path.read_text(encoding="utf-8"))

        rocq_agent = self._rocq_agent_type(options.get("agent", agent.type))
        agent_payload = dict(payload.get("agent", {}) or {})
        agent_payload["type"] = rocq_agent
        override = rocq_agent != self._rocq_agent_type(agent.type)
        model = options.get("model", _default_agent_model(rocq_agent) if override else agent.model)
        if rocq_agent == "codex_cli":
            agent_payload["reasoning_effort"] = options.get("reasoning_effort", agent.reasoning_effort or "high")
        else:
            agent_payload.pop("reasoning_effort", None)
        if model:
            agent_payload["model"] = str(model)
        else:
            agent_payload.pop("model", None)
        agent_payload["approval"] = options.get(
            "approval",
            "acceptEdits"
            if rocq_agent == "claude_code"
            else agent_payload.get("approval", "never"),
        )
        timeout_key = {"rq1-agent": "task_timeout", "rq2-events": "event_timeout", "rq2": "repair_timeout"}
        key = timeout_key.get(stage.command.lower(), "task_timeout")
        timeout_seconds = options.get(key, options.get("agent_timeout", options.get("task_timeout", 300)))
        if timeout_seconds is not None:
            agent_payload["timeout_seconds"] = int(timeout_seconds)
        payload["agent"] = agent_payload

        if "rocq_timeout" in options:
            project_payload = dict(payload.get("project", {}) or {})
            project_payload["timeout_seconds"] = int(options["rocq_timeout"])
            payload["project"] = project_payload

        if stage.command.lower() == "rq2" or "repair_strategy" in options:
            payload["repair_strategy"] = str(options.get("repair_strategy", rocq_agent))

        self._limit_rocq_payload(payload, options)
        self._absolutize_rocq_payload(payload, base_path.parent)

        output_dir.mkdir(parents=True, exist_ok=True)
        generated.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return generated

    def _limit_rocq_payload(self, payload: dict[str, Any], options: dict[str, Any]) -> None:
        event_limit = self._optional_int(options.get("event_limit"))
        task_limit = self._optional_int(options.get("task_limit"))
        variant_limit = self._optional_int(options.get("variant_limit_per_task"))

        events = payload.get("events")
        if isinstance(events, list):
            if task_limit is not None:
                selected_tasks: list[str] = []
                filtered_events = []
                for event in events:
                    if not isinstance(event, dict):
                        continue
                    task_id = str(event.get("task_id", ""))
                    if task_id not in selected_tasks:
                        if len(selected_tasks) >= task_limit:
                            continue
                        selected_tasks.append(task_id)
                    filtered_events.append(event)
                events = filtered_events
            if event_limit is not None:
                events = events[:event_limit]
            payload["events"] = events

        selected_task_ids = {
            str(event.get("task_id"))
            for event in payload.get("events", []) or []
            if isinstance(event, dict) and event.get("task_id")
        }
        variants = payload.get("variants")
        if not isinstance(variants, list) or not selected_task_ids:
            return

        kept: list[dict[str, Any]] = []
        counts: dict[str, int] = {}
        for variant in variants:
            if not isinstance(variant, dict):
                continue
            task_id = str(variant.get("task_id", ""))
            if task_id not in selected_task_ids:
                continue
            if variant_limit is not None and counts.get(task_id, 0) >= variant_limit:
                continue
            kept.append(variant)
            counts[task_id] = counts.get(task_id, 0) + 1
        payload["variants"] = kept

    def _absolutize_rocq_payload(self, payload: dict[str, Any], base_dir: Path) -> None:
        project = payload.get("project")
        if isinstance(project, dict) and project.get("root"):
            project["root"] = self._resolve_rocq_payload_path(base_dir, project["root"])

        for section in ("agent_tasks", "variants"):
            for item in payload.get(section, []) or []:
                if isinstance(item, dict) and item.get("path"):
                    item["path"] = self._resolve_rocq_payload_path(base_dir, item["path"])

        for event in payload.get("events", []) or []:
            if not isinstance(event, dict):
                continue
            edit = event.get("edit")
            if not isinstance(edit, dict):
                continue
            for key in ("changed_task_path", "patch_path"):
                if edit.get(key):
                    edit[key] = self._resolve_rocq_payload_path(base_dir, edit[key])

    def _resolve_rocq_payload_path(self, base_dir: Path, value: Any) -> str:
        path = Path(str(value))
        if path.is_absolute():
            return str(path)
        repo_candidate = self.repo_root / path
        if repo_candidate.exists():
            return str(repo_candidate)
        return str((base_dir / path).resolve())

    @staticmethod
    def _verus_agent_type(value: Any) -> str:
        normalized = str(value).replace("_", "-")
        if normalized in {"claude", "claude-code"}:
            return "claude-code"
        if normalized in {"codex", "codex-cli"}:
            return "codex-cli"
        if normalized in {"opencode", "open-code"}:
            return "opencode"
        return normalized

    @staticmethod
    def _rocq_agent_type(value: Any) -> str:
        normalized = str(value).replace("-", "_")
        if normalized in {"claude", "claude_code"}:
            return "claude_code"
        if normalized in {"codex", "codex_cli"}:
            return "codex_cli"
        if normalized in {"opencode", "open_code"}:
            return "opencode"
        return normalized
