---
name: verus-syntax-check
description: Quick syntax pre-check for common Verus mistakes before running the full verifier. Runs in <1 second.
allowed-tools: Bash
---

# Verus Syntax Check — Fast Pre-verification Lint

Quickly check for common Verus syntax and proof pattern errors before running the full verifier.
This runs in under 1 second (pure regex/pattern matching, no compilation needed).

## Usage

```bash
python .claude/skills/verus-syntax-check/scripts/verus-syntax-check.py <file.rs>
```

## Output Format

Returns JSON with:
- `file`: path to checked file
- `issues_found`: number of issues detected
- `issues`: array of issue objects with:
  - `line`: line number
  - `severity`: "error" or "warning"
  - `issue`: description of the problem
  - `fix`: suggested fix

## What It Checks

1. spec fn used inside `by(bit_vector)` block
2. const variable used inside `by(bit_vector)` block
3. `by(compute_only)` or `by(compute)` with non-constant expressions
4. `decreases` clause before `ensures` (wrong position)
5. `assert forall` using `==>` instead of `implies`
6. Use of `assume()` or `admit()` (usually forbidden)
7. `integer_ring` proof fn with non-empty body
8. Non-Verus keywords in proof blocks (`fix`, `intro`, `show`)
9. `by(nonlinear_arith)` without requires clause
10. `+`, `-`, `*` operators inside `by(bit_vector)` (should use add/sub/mul)
11. Unclosed `verus!{}` macro
12. Missing `reveal()` for functions marked `#[verifier::opaque]`

## When to Use

Run this BEFORE running the full Verus verifier to catch simple mistakes quickly.
Saves 10-30 seconds per avoidable compilation cycle.
