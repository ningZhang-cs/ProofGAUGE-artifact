---
name: verus-check
description: Run Verus verification with structured error analysis and strategy recommendations. Use this instead of running verus directly.
allowed-tools: Bash
---

# Verus Check — Enhanced Verification Tool

Run Verus verification on a file and get structured error analysis with strategy recommendations.

## Usage

```bash
python .claude/skills/verus-check/scripts/verus-check.py <file.rs> [--verus-path PATH] [--rlimit N] [--max-errors N]
```

## Output Format

Returns JSON with:
- `success`: whether all functions verified
- `verified`: number of verified functions
- `errors`: number of failed functions
- `verus_errors`: number of individual Verus errors
- `compilation_error`: whether there was a compilation error
- `timeout`: whether verification timed out
- `time_seconds`: wall-clock time
- `error_details`: array of structured error objects with:
  - `type`: error type classification
  - `message`: original error message
  - `line`: line number of error
  - `trace`: condensed trace text
  - `suggested_strategy`: recommended fix strategy
  - `relevant_rule`: reference to relevant proof rule

## When to Use

Always use this tool instead of running `verus` directly. It provides:
1. Structured JSON output (easier to parse than raw verus output)
2. Error classification by type
3. Strategy recommendations based on error patterns
4. Relevant rule references from the proof guide
