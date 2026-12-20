from __future__ import annotations

from pathlib import Path


class PromptBuilder:
    @staticmethod
    def verification_prompt(verus_path: str, custom_prompt: str | None = None,
                            skills_config: str | None = None) -> str:
        if custom_prompt:
            return custom_prompt.replace("{verus_path}", verus_path)

        template_name = "verification"
        if skills_config == "none":
            template_name = "verification-baseline"
        elif skills_config == "ver_success_first":
            template_name = "verification-success-first"
        elif skills_config == "ver_efficiency_first":
            template_name = "verification-efficiency-first"
        elif skills_config == "maintainable_prove":
            template_name = "verification-maintainable"

        template = PromptBuilder._load_template(template_name)
        if template:
            return template.replace("{verus_path}", verus_path)

        if skills_config in (None, "none"):
            return f"""You are completing a Verus proof task.

Edit only `task.rs`.
Use only files in the current workspace. Do not inspect parent directories,
source datasets, hidden oracle folders, or any reference solution.

Goal:
- Complete the proof in `task.rs` so that Verus verifies the file.
- Preserve all `requires`, `ensures`, `recommends`, `spec fn` definitions, function signatures, and executable behavior exactly.
- Prefer editing only proof/ghost code (assertions, loop invariants, proof blocks, proof helper calls).
- Do not introduce any NEW `assume()`, `admit()`, `todo!()`, `unimplemented!()`, `assert(false)`, or `#[verifier::external_body]` (preserve any pre-existing stubs already present in `task.rs`).
- Verify with:
  {verus_path} --output-json --error-format=json --time task.rs

Stop after `task.rs` verifies."""

        tools = (
            "Available tools (if present in workspace):\n"
            "- verus-syntax-check: python .agents/skills/"
            "verus-syntax-check/scripts/verus-syntax-check.py task.rs\n"
            "- verus-check: python .agents/skills/"
            f"verus-check/scripts/verus-check.py task.rs --verus-path {verus_path}\n"
            "- vstd-search: python .agents/skills/"
            "vstd-search/scripts/vstd-search.py --query \"your query\"\n"
            "- Reference: .agents/skills/verus-proof-guide/SKILL.md "
            "and .agents/skills/verus-vstd-reference/SKILL.md"
        )
        return f"""You have a Verus source file at ./task.rs \
that needs formal verification.
Your goal: fill in the proof body so that verus verifies.

Rules:
- Do NOT modify requires, ensures, or function signatures
- Do NOT use assume() or admit()
- Only modify proof/ghost code (assertions, loop invariants, proof blocks)
- Run verus to check your changes after each modification
- If verus reports errors, analyze them and fix

{tools}

The verus binary is at: {verus_path}

Start by reading task.rs, then run verus-syntax-check, \
then verus-check."""

    @staticmethod
    def proof_maintenance_prompt(
        verus_path: str,
        custom_prompt: str | None = None,
    ) -> str:
        if custom_prompt:
            return custom_prompt.replace("{verus_path}", verus_path)

        template = PromptBuilder._load_template("proof-maintenance")
        if template:
            return template.replace("{verus_path}", verus_path)

        return f"""You have an already verified Verus file at ./task.rs.
The original input is also available at ./original.rs.

Goal: improve proof maintainability without changing executable behavior or
the specification.

Rules:
- Do NOT change requires, ensures, spec fn bodies, signatures, or exec code.
- Only edit proof/ghost code: invariants, asserts, proof blocks, proof helper
  bodies, reveals, broadcasts, and ghost variables.
- Do NOT add assume() or admit().
- Prefer smaller, more local, and faster-verifying proofs.
- Run `{verus_path} --output-json --error-format=json --time task.rs` after
  edits and keep only a verifying version.
- If no safe improvement is available, leave task.rs unchanged.

Time budget: 15 minutes max. Try at most 3-4 distinct simplification
strategies before stopping.
"""

    @staticmethod
    def _load_template(name: str) -> str | None:
        search_paths = [
            Path.cwd() / "config" / "prompts" / f"{name}.txt",
        ]

        project_root = Path(__file__).resolve().parents[3]
        search_paths.append(project_root / "config" / "prompts" / f"{name}.txt")

        for path in search_paths:
            if path.is_file():
                try:
                    return path.read_text(encoding="utf-8")
                except OSError:
                    continue

        return None
