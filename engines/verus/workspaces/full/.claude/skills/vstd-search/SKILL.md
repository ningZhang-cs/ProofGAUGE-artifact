---
name: vstd-search
description: Search Verus vstd standard library for relevant lemmas and axioms. Returns signatures and ensures clauses.
allowed-tools: Bash
---

# vstd Search — Standard Library Lookup

Search the Verus vstd standard library for relevant lemmas, axioms, and spec functions.

## Usage

```bash
python .claude/skills/vstd-search/scripts/vstd-search.py --query "Seq push length"
python .claude/skills/vstd-search/scripts/vstd-search.py --type Seq --operation push
python .claude/skills/vstd-search/scripts/vstd-search.py --keyword "filter" --kind lemma
python .claude/skills/vstd-search/scripts/vstd-search.py --name "axiom_seq_push_len"
```

## Output Format

Returns JSON with an array of results, each containing:
- `name`: function name
- `kind`: function kind with usage hint (e.g., "broadcast_proof (auto-fires, do NOT call)")
- `signature`: function signature with requires/ensures
- `ensures`: ensures clauses
- `requires`: requires clauses (if any)
- `triggers`: trigger expressions (if any)
- `module`: source module path

## When to Use

- When you need to find a vstd lemma for a specific operation (e.g., "how to prove seq filter length")
- When you need the exact signature of an axiom or lemma
- When you're unsure if something is a broadcast axiom (auto) vs lemma (must call)
- Before writing custom lemmas — check if vstd already has what you need
