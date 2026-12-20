from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

from proofgauge_rocq.core.json_io import read_json, write_json
from proofgauge_rocq.extractors.theorem_blocks import TheoremBlockExtractor


THEOREM_HEAD_RE = re.compile(
    r"^\s*(?:Theorem|Lemma|Corollary|Proposition|Fact|Example)\s+(?P<name>\w+)\s*:",
    re.DOTALL,
)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Prepare RQ2 event-repair config from successful RQ1 agent variants."
    )
    parser.add_argument("--base-config", required=True, type=Path)
    parser.add_argument("--rq1-json", required=True, type=Path)
    parser.add_argument("--output-config", required=True, type=Path)
    parser.add_argument("--limit", default=0, type=int, help="0 means no event/variant limit.")
    parser.add_argument(
        "--repair-strategy",
        default=None,
        help="Defaults to the base config repair_strategy.",
    )
    args = parser.parse_args()

    base_config_path = args.base_config.resolve()
    rq1_json_path = args.rq1_json.resolve()
    base = read_json(base_config_path)
    rq1 = read_json(rq1_json_path)

    task_dependencies = {
        item["task_id"]: item.get("compile_before", [])
        for item in base.get("agent_tasks", [])
    }
    task_specs = {item["task_id"]: item for item in base.get("agent_tasks", [])}
    successful = [
        item
        for item in rq1.get("variants", [])
        if item.get("verifier", {}).get("success") is True
    ]
    if args.limit:
        successful = successful[: args.limit]

    variants = [
        {
            "task_id": item["task_id"],
            "variant_id": item["variant_id"],
            "path": str(_resolve_record_path(item["path"], rq1_json_path.parent)),
            "theorem_name": item.get("theorem_name"),
            "source": item.get("source"),
            "compile_before": (
                task_dependencies.get(item["task_id"])
                or base.get("project", {}).get("compile_before", [])
            ),
        }
        for item in successful
    ]
    events = _events_for_tasks(task_specs, variants, base_config_path.parent)
    hidden_oracles = _write_hidden_oracles(
        events=events,
        variants=variants,
        output_config=args.output_config.resolve(),
    )
    repair_strategy = args.repair_strategy or base.get("repair_strategy", "codex_cli")
    config = {
        **base,
        "dataset_id": base.get("dataset_id", "coqstoq") + "-rq2-events",
        "repair_strategy": repair_strategy,
        "variants": variants,
        "events": events,
    }
    config.pop("agent_tasks", None)

    output_config = args.output_config.resolve()
    write_json(output_config, config)
    write_json(
        output_config.with_suffix(".manifest.json"),
        {
            "base_config": str(base_config_path),
            "rq1_json": str(rq1_json_path),
            "successful_variants": len(successful),
            "variants": len(variants),
            "events": len(events),
            "event_source": "Base admitted task theorem statements, not RQ1 variants.",
            "event_schema": "contract-evolution: duplicate public proposition as conjunction",
            "oracle_policy": (
                "Hidden reference repairs are written only for feasibility audit; "
                "they are not included in public event config or copied into repair workspaces."
            ),
            "hidden_oracles": hidden_oracles,
        },
    )
    print(
        json.dumps(
            {
                "output_config": str(output_config),
                "variants": len(variants),
                "events": len(events),
                "repair_strategy": repair_strategy,
            },
            indent=2,
        )
    )


def _events_for_tasks(
    task_specs: dict[str, dict[str, object]],
    variants: list[dict[str, object]],
    base_dir: Path,
) -> list[dict[str, object]]:
    seen: set[str] = set()
    events = []
    for variant in variants:
        task_id = str(variant["task_id"])
        if task_id in seen:
            continue
        seen.add(task_id)
        theorem_name = str(variant["theorem_name"])
        task_spec = task_specs[task_id]
        source_path = _resolve_record_path(str(task_spec["path"]), base_dir)
        statement = _duplicate_contract_statement(source_path, theorem_name)
        events.append(
            {
                "event_id": f"duplicate_contract__{task_id}",
                "task_id": task_id,
                "description": (
                    "Synthetic contract-evolution event: expose the existing "
                    "theorem guarantee as two explicit conjunctive obligations."
                ),
                "change_type": "contract-evolution",
                "changed_symbols": [theorem_name],
                "edit": {
                    "kind": "replace_theorem_statement",
                    "theorem_name": theorem_name,
                    "statement": statement,
                },
            }
        )
    return events


def _write_hidden_oracles(
    *,
    events: list[dict[str, object]],
    variants: list[dict[str, object]],
    output_config: Path,
) -> dict[str, str]:
    output_config.parent.mkdir(parents=True, exist_ok=True)
    oracle_dir = output_config.parent / "hidden_oracles"
    oracle_dir.mkdir(parents=True, exist_ok=True)
    first_variant_by_task: dict[str, dict[str, object]] = {}
    for variant in variants:
        first_variant_by_task.setdefault(str(variant["task_id"]), variant)

    result = {}
    for event in events:
        task_id = str(event["task_id"])
        variant = first_variant_by_task[task_id]
        theorem_name = str(event["edit"]["theorem_name"])
        variant_path = Path(str(variant["path"]))
        source = variant_path.read_text()
        oracle = _duplicate_oracle_repair(
            source,
            theorem_name=theorem_name,
            statement=str(event["edit"]["statement"]),
        )
        oracle_path = oracle_dir / f"{event['event_id']}.v"
        oracle_path.write_text(oracle)
        result[str(event["event_id"])] = str(oracle_path)
    return result


def _resolve_record_path(value: str, base_dir: Path) -> Path:
    path = Path(value)
    if path.is_absolute():
        return path
    cwd_path = (Path.cwd() / path).resolve()
    if cwd_path.exists():
        return cwd_path
    return (base_dir / path).resolve()


def _duplicate_contract_statement(path: Path, theorem_name: str) -> str:
    extractor = TheoremBlockExtractor()
    block = extractor.find(path.read_text(), theorem_name).text
    statement = _statement_from_block(block)
    proposition = _proposition_from_statement(statement, theorem_name)
    return f"Theorem {theorem_name} :\n  ({proposition}) /\\ ({proposition})."


def _duplicate_oracle_repair(content: str, *, theorem_name: str, statement: str) -> str:
    extractor = TheoremBlockExtractor()
    block = extractor.find(content, theorem_name).text
    body = _proof_body(block)
    proof = "Proof.\n  split.\n  {\n" + _indent(body, 4) + "\n  }\n  {\n" + _indent(body, 4) + "\n  }\nQed."
    return extractor.replace(
        content,
        theorem_name=theorem_name,
        statement=statement,
        proof=proof,
    )


def _proof_body(block: str) -> str:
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
    return "\n".join(lines[start:end]).strip()


def _indent(text: str, spaces: int) -> str:
    prefix = " " * spaces
    return "\n".join(prefix + line if line.strip() else "" for line in text.splitlines())


def _statement_from_block(block: str) -> str:
    lines = block.splitlines()
    statement_lines = []
    for line in lines:
        statement_lines.append(line)
        if line.rstrip().endswith("."):
            break
    return "\n".join(statement_lines).strip()


def _proposition_from_statement(statement: str, theorem_name: str) -> str:
    match = THEOREM_HEAD_RE.match(statement)
    if not match or match.group("name") != theorem_name:
        raise ValueError(f"Could not parse theorem statement for {theorem_name}")
    after_colon = statement[match.end() :].strip()
    if not after_colon.endswith("."):
        raise ValueError(f"Theorem statement does not end in period: {theorem_name}")
    return after_colon[:-1].strip()


if __name__ == "__main__":
    main()
