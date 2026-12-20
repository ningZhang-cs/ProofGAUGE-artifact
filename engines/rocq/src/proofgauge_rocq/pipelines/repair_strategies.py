from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

from proofgauge_rocq.agents.factory import create_agent
from proofgauge_rocq.core.json_io import write_json
from proofgauge_rocq.core.models import AgentConfig, MaintenanceEventSpec, VariantSpec
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor


@dataclass(frozen=True)
class RepairCandidate:
    candidate_id: str
    content: str
    description: str
    metadata: dict[str, Any] = field(default_factory=dict)


class RepairStrategy(Protocol):
    def generate(
        self,
        *,
        original_content: str,
        changed_content: str,
        event: MaintenanceEventSpec,
        variant: VariantSpec,
        trial_dir: Path | None = None,
    ) -> list[RepairCandidate]:
        pass


class GenericTacticSearchRepairStrategy:
    def __init__(self, extractor: TheoremBlockExtractor | None = None):
        self._extractor = extractor or TheoremBlockExtractor()

    def generate(
        self,
        *,
        original_content: str,
        changed_content: str,
        event: MaintenanceEventSpec,
        variant: VariantSpec,
        trial_dir: Path | None = None,
    ) -> list[RepairCandidate]:
        del original_content
        del variant
        del trial_dir
        theorem_name = event.edit.theorem_name
        old_block = self._extractor.find(changed_content, theorem_name)
        old_body = _extract_proof_body(old_block.text)
        candidates: list[RepairCandidate] = []

        for index, proof in enumerate(_generic_proofs(old_body)):
            content = self._extractor.replace(
                changed_content,
                theorem_name=theorem_name,
                statement=event.edit.statement,
                proof=proof,
            )
            candidates.append(
                RepairCandidate(
                    candidate_id=f"generic_{index:02d}",
                    content=content,
                    description="generic proof/tactic template",
                )
            )

        if "/\\" in event.edit.statement:
            for index, proof in enumerate(_conjunction_repairs(old_body)):
                content = self._extractor.replace(
                    changed_content,
                    theorem_name=theorem_name,
                    statement=event.edit.statement,
                    proof=proof,
                )
                candidates.append(
                    RepairCandidate(
                        candidate_id=f"conjunction_{index:02d}",
                        content=content,
                        description="split conjunction and reuse/mutate old proof",
                    )
                )

        return _dedupe_candidates(candidates)


class CodexCliRepairStrategy:
    def __init__(
        self,
        *,
        agent_config: AgentConfig,
        coqc_args: list[str],
    ):
        self._agent_config = agent_config
        self._agent = create_agent(agent_config)
        self._coqc_args = coqc_args

    def generate(
        self,
        *,
        original_content: str,
        changed_content: str,
        event: MaintenanceEventSpec,
        variant: VariantSpec,
        trial_dir: Path | None = None,
    ) -> list[RepairCandidate]:
        del original_content
        del variant
        if trial_dir is None:
            return []

        repair_work_path = trial_dir / "repair_work.v"
        repair_work_path.write_text(changed_content)
        stream_ext = ".stream.jsonl" if self._agent_prefix() == "codex" else ".stream.txt"
        run = self._agent.run(
            prompt=self._repair_prompt(event, repair_work_path.name),
            workdir=trial_dir,
            stream_path=trial_dir / f"{self._agent_prefix()}_repair{stream_ext}",
            last_message_path=trial_dir / f"{self._agent_prefix()}_repair.last.txt",
        )
        write_json(trial_dir / f"{self._agent_prefix()}_repair.run.json", {
            "exit_code": run.exit_code,
            "elapsed_seconds": run.elapsed_seconds,
            "attempts": run.attempts,
            "tokens_used": run.tokens_used,
            "total_input_tokens": run.total_input_tokens,
            "cached_input_tokens": run.cached_input_tokens,
            "total_output_tokens": run.total_output_tokens,
            "reasoning_output_tokens": run.reasoning_output_tokens,
            "non_cached_tokens": run.non_cached_tokens,
            "total_turns": run.total_turns,
            "tool_calls": run.tool_calls,
            "timeout_seconds": self._agent_config.timeout_seconds,
            "model": run.model or self._agent_config.model,
            "reasoning_effort": run.reasoning_effort or self._agent_config.reasoning_effort,
            "codex_cli_version": run.codex_cli_version,
            "session_id": run.session_id,
            "token_source": run.token_source,
        })
        if not repair_work_path.is_file():
            return []

        repaired = repair_work_path.read_text()
        return [
            RepairCandidate(
                candidate_id=self._agent_config.type,
                content=repaired,
                description=f"{self._agent_config.type} repair, exit_code={run.exit_code}",
                metadata={"agent_run": run.to_dict()},
            )
        ]

    def _repair_prompt(self, event: MaintenanceEventSpec, filename: str) -> str:
        coqc_args = " ".join(self._coqc_args)
        changed_task_note = (
            "\nA public `changed_task.v` file is present. It shows the intended "
            "post-event task shape but does not contain an oracle proof. Use it "
            "to apply the event surface to the file you are repairing.\n"
            if event.edit.kind == "replace_file"
            else ""
        )
        return f"""You are repairing a Coq proof after a public maintenance event.

Edit only `{filename}`.
Use only files in the current workspace. Do not inspect parent directories,
source datasets, hidden oracle folders, or any reference solution.

Event:
- id: {event.event_id}
- type: {event.change_type}
- theorem: {event.edit.theorem_name}
- description: {event.description}

Required public statement:
{event.edit.statement}
{changed_task_note}

Rules:
- Repair the target theorem so the public statement is proved exactly as written.
- If `changed_task.v` is present, preserve its public non-proof event changes.
- Preserve imports, definitions, and unrelated theorem statements (if you need an extra standard library tactic such as `Lia`, add a separate `Require Import` line rather than modifying existing import lines).
- Prefer editing only the proof of `{event.edit.theorem_name}`.
- Do not weaken the statement, add assumptions, or change unrelated definitions.
- Do not use `Admitted`, `admit`, `Axiom`, `Parameter`, `Abort`, or unsound shortcuts.
- Verify with:
  opam exec --switch=coq-8.18 -- coqc {coqc_args} {filename}

Stop after `{filename}` verifies."""

    def _agent_prefix(self) -> str:
        return _agent_prefix(self._agent_config.type)


class RepairStrategyFactory:
    def __init__(
        self,
        *,
        agent_config: AgentConfig | None = None,
        coqc_args: list[str] | None = None,
    ):
        self._agent_config = agent_config or AgentConfig()
        self._coqc_args = coqc_args or []

    def create(self, strategy_name: str) -> RepairStrategy:
        if strategy_name == "generic_tactic_search":
            return GenericTacticSearchRepairStrategy()
        if strategy_name in {"codex", "codex_cli", "codex-cli", "agy", "agy_cli", "agy-cli", "claude", "claude_code", "opencode", "open_code"}:
            return CodexCliRepairStrategy(
                agent_config=self._agent_config,
                coqc_args=self._coqc_args,
            )
        raise ValueError(f"Unsupported repair strategy: {strategy_name}")


def _agent_prefix(agent_type: str) -> str:
    if agent_type in {"agy", "agy_cli", "agy-cli"}:
        return "agy"
    if agent_type in {"claude", "claude_code"}:
        return "claude"
    if agent_type in {"opencode", "open_code"}:
        return "opencode"
    return "codex"


def _generic_proofs(old_body: str) -> list[str]:
    proofs = [
        "Proof.\n  auto.\nQed.",
        "Proof.\n  intuition auto.\nQed.",
        "Proof.\n  firstorder.\nQed.",
        "Proof.\n  intros; auto.\nQed.",
        "Proof.\n  intros; intuition auto.\nQed.",
        "Proof.\n  intros; split; auto.\nQed.",
        "Proof.\n  intros; split; auto with zfc.\nQed.",
    ]
    old_body_text = old_body.strip()
    if old_body_text:
        proofs.append(f"Proof.\n{_indent(old_body_text)}\nQed.")
    return proofs


def _conjunction_repairs(old_body: str) -> list[str]:
    stripped = old_body.strip()
    candidates = []
    if stripped:
        candidates.append(f"Proof.\n  split.\n{_bulletize(stripped)}\nQed.")
    if "exists true" in stripped:
        candidates.append(
            "Proof.\n"
            + _indent(_replace_once(stripped, "exists true", "split; [exists true | exists false]"))
            + "\nQed."
        )
        candidates.append(
            "Proof.\n"
            "  intros.\n"
            "  unfold Paire; simpl.\n"
            "  split; [exists true | exists false]; simpl; auto with zfc.\n"
            "Qed."
        )
    return candidates


def _extract_proof_body(block: str) -> str:
    lines = block.splitlines()
    start = 1
    for index, line in enumerate(lines):
        if re.match(r"^\s*Proof\b", line):
            start = index + 1
            break
    end = len(lines)
    for index in range(len(lines) - 1, -1, -1):
        if re.match(r"^\s*(?:Qed|Defined|Admitted)\.", lines[index]):
            end = index
            break
    return "\n".join(lines[start:end])


def _bulletize(body: str) -> str:
    lines = body.splitlines()
    if not lines:
        return ""
    first = f"  - {lines[0].strip()}"
    rest = [f"    {line.strip()}" for line in lines[1:]]
    second = [line.replace("exists true", "exists false", 1) for line in lines]
    second_first = f"  - {second[0].strip()}"
    second_rest = [f"    {line.strip()}" for line in second[1:]]
    return "\n".join([first, *rest, second_first, *second_rest])


def _indent(body: str) -> str:
    return "\n".join(f"  {line}" if line.strip() else "" for line in body.splitlines())


def _replace_once(text: str, old: str, new: str) -> str:
    return text.replace(old, new, 1)


def _dedupe_candidates(candidates: list[RepairCandidate]) -> list[RepairCandidate]:
    seen: set[str] = set()
    result: list[RepairCandidate] = []
    for candidate in candidates:
        if candidate.content in seen:
            continue
        seen.add(candidate.content)
        result.append(candidate)
    return result
