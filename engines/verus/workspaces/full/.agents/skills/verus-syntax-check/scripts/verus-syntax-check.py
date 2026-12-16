#!/usr/bin/env python3
import argparse
import json
import re
import sys


def read_file(path: str) -> str:
    with open(path, encoding="utf-8") as f:
        return f.read()


def find_blocks(code: str, block_type: str):
    blocks = []
    lines = code.split("\n")

    pattern = re.compile(r'\bby\s*\(\s*' + re.escape(block_type) + r'\s*\)')

    for i, line in enumerate(lines):
        match = pattern.search(line)
        if match:
            text_from_here = "\n".join(lines[i:])
            brace_start = text_from_here.find("{")
            if brace_start == -1:
                blocks.append((i + 1, i + 1, line))
                continue

            depth = 0
            block_start = None
            block_end = None
            for j, ch in enumerate(text_from_here[brace_start:], brace_start):
                if ch == "{":
                    if depth == 0:
                        block_start = j
                    depth += 1
                elif ch == "}":
                    depth -= 1
                    if depth == 0:
                        block_end = j
                        break

            if block_start is not None and block_end is not None:
                block_content = text_from_here[block_start:block_end + 1]
                lines_before = text_from_here[:block_start].count("\n")
                lines_in_block = block_content.count("\n")
                start_line = i + 1 + lines_before
                end_line = start_line + lines_in_block
                blocks.append((i + 1, end_line, block_content))
            else:
                blocks.append((i + 1, i + 1, line))

    return blocks


def find_requires_for_by_block(code: str, by_line_idx: int) -> bool:
    lines = code.split("\n")
    search_range = lines[by_line_idx:min(by_line_idx + 5, len(lines))]
    search_text = "\n".join(search_range)
    return "requires" in search_text


def check_bit_vector_spec_fn(code: str, lines: list) -> list:
    issues = []
    blocks = find_blocks(code, "bit_vector")

    spec_fn_pattern = re.compile(r'\b(?:open\s+)?spec\s+fn\s+(\w+)')
    spec_fns = set()
    for match in spec_fn_pattern.finditer(code):
        spec_fns.add(match.group(1))

    if not spec_fns:
        return issues

    for start, end, content in blocks:
        for fn_name in spec_fns:
            if re.search(r'\b' + re.escape(fn_name) + r'\s*\(', content):
                block_lines = content.split("\n")
                for j, bl in enumerate(block_lines):
                    if re.search(r'\b' + re.escape(fn_name) + r'\s*\(', bl):
                        issues.append({
                            "line": start + j,
                            "severity": "error",
                            "issue": f"spec fn '{fn_name}' used inside by(bit_vector) block",
                            "fix": f"Inline the body of '{fn_name}' directly into the assertion"
                        })
                        break

    return issues


def check_bit_vector_arithmetic(code: str, lines: list) -> list:
    issues = []
    blocks = find_blocks(code, "bit_vector")

    for start, end, content in blocks:
        block_lines = content.split("\n")
        for j, bl in enumerate(block_lines):
            stripped = bl.split("//")[0]
            if re.search(r'(?<!=)\s*\+\s*(?!=)', stripped) and 'requires' not in stripped:
                issues.append({
                    "line": start + j,
                    "severity": "warning",
                    "issue": "'+' operator inside by(bit_vector) block",
                    "fix": "Use 'add(a, b)' instead of 'a + b' inside bit_vector blocks"
                })
            if re.search(r'(?<!-)\s*-\s*(?!>)', stripped) and 'requires' not in stripped and '->' not in stripped:
                if re.search(r'\w\s*-\s*\w', stripped):
                    issues.append({
                        "line": start + j,
                        "severity": "warning",
                        "issue": "'-' operator inside by(bit_vector) block",
                        "fix": "Use 'sub(a, b)' instead of 'a - b' inside bit_vector blocks"
                    })
            if re.search(r'\w\s*\*\s*\w', stripped) and 'requires' not in stripped:
                issues.append({
                    "line": start + j,
                    "severity": "warning",
                    "issue": "'*' operator inside by(bit_vector) block",
                    "fix": "Use 'mul(a, b)' instead of 'a * b' inside bit_vector blocks"
                })

    return issues


def check_nonlinear_arith_requires(code: str, lines: list) -> list:
    issues = []
    blocks = find_blocks(code, "nonlinear_arith")

    for start, end, content in blocks:
        if not find_requires_for_by_block(code, start - 1):
            issues.append({
                "line": start,
                "severity": "warning",
                "issue": "by(nonlinear_arith) without requires clause",
                "fix": "Add 'requires' with all variable facts needed by the nonlinear solver. "
                       "Solver modes do NOT propagate context from outside."
            })

    return issues


def check_assert_forall_implies(code: str, lines: list) -> list:
    issues = []

    in_assert_forall = False

    for i, line in enumerate(lines):
        stripped = line.split("//")[0]

        if re.search(r'\bassert\s+forall\b', stripped):
            in_assert_forall = True

        if in_assert_forall:
            if '==>' in stripped:
                issues.append({
                    "line": i + 1,
                    "severity": "error",
                    "issue": "assert forall uses '==>' instead of 'implies'",
                    "fix": "Replace '==>' with 'implies' in assert forall statements. "
                           "Correct: assert forall |x| P(x) implies Q(x) by { ... }"
                })
            if '{' in stripped or ';' in stripped:
                in_assert_forall = False

    return issues


def check_assume_admit(code: str, lines: list) -> list:
    issues = []

    for i, line in enumerate(lines):
        stripped = line.split("//")[0]

        if re.search(r'\bassume\s*\(', stripped):
            issues.append({
                "line": i + 1,
                "severity": "warning",
                "issue": "assume() used — this is typically not allowed in final proofs",
                "fix": "Replace assume() with a proper proof. assume() makes the proof unsound."
            })

        if re.search(r'\badmit\s*\(', stripped):
            issues.append({
                "line": i + 1,
                "severity": "warning",
                "issue": "admit() used — this skips verification",
                "fix": "Replace admit() with a proper proof. admit() makes the proof unsound."
            })

    return issues


def check_decreases_position(code: str, lines: list) -> list:
    issues = []

    for i, line in enumerate(lines):
        stripped = line.strip()

        if re.match(r'\bdecreases\b', stripped):
            for j in range(i + 1, min(i + 10, len(lines))):
                next_stripped = lines[j].strip()
                if re.match(r'\bensures\b', next_stripped):
                    issues.append({
                        "line": i + 1,
                        "severity": "error",
                        "issue": "decreases clause appears before ensures clause",
                        "fix": "Move decreases clause after ensures. Correct order: requires → ensures → decreases"
                    })
                    break
                if next_stripped.startswith("{") or next_stripped.startswith("//"):
                    break

    return issues


def check_non_verus_keywords(code: str, lines: list) -> list:
    issues = []

    for i, line in enumerate(lines):
        stripped = line.split("//")[0].strip()

        for keyword in ["fix ", "intro ", "show "]:
            if stripped.startswith(keyword):
                issues.append({
                    "line": i + 1,
                    "severity": "error",
                    "issue": f"'{keyword.strip()}' is not a Verus keyword (possibly from Coq/Lean)",
                    "fix": "Verus proofs use assert, reveal, and function calls — not tactics like fix/intro/show"
                })

    return issues


def check_integer_ring_body(code: str, lines: list) -> list:
    issues = []
    blocks = find_blocks(code, "integer_ring")

    for start, end, content in blocks:
        inner = content.strip()
        if inner.startswith("{") and inner.endswith("}"):
            body = inner[1:-1].strip()
            if body:
                issues.append({
                    "line": start,
                    "severity": "error",
                    "issue": "by(integer_ring) block has non-empty body",
                    "fix": "The body of a by(integer_ring) block must be empty. "
                           "Remove all statements from inside the block."
                })

    return issues


def check_verus_macro_balance(code: str, lines: list) -> list:
    issues = []

    for i, line in enumerate(lines):
        if 'verus!' in line and '{' in line:
            remaining = "\n".join(lines[i:])
            idx = remaining.find('verus!')
            if idx == -1:
                continue
            idx = remaining.find('{', idx)
            if idx == -1:
                continue

            depth = 0
            found_close = False
            for ch in remaining[idx:]:
                if ch == '{':
                    depth += 1
                elif ch == '}':
                    depth -= 1
                    if depth == 0:
                        found_close = True
                        break

            if not found_close:
                issues.append({
                    "line": i + 1,
                    "severity": "error",
                    "issue": "verus!{} macro appears to be unclosed",
                    "fix": "Check brace matching for the verus!{} macro"
                })

    return issues


def check_opaque_without_reveal(code: str, lines: list) -> list:
    issues = []

    opaque_fns = set()
    for i, line in enumerate(lines):
        if '#[verifier::opaque]' in line or '#[verifier(opaque)]' in line:
            for j in range(i + 1, min(i + 5, len(lines))):
                fn_match = re.search(r'\bfn\s+(\w+)', lines[j])
                if fn_match:
                    opaque_fns.add(fn_match.group(1))
                    break

    if not opaque_fns:
        return issues

    for fn_name in opaque_fns:
        reveal_pattern = re.compile(r'\breveal\s*\(\s*' + re.escape(fn_name) + r'\s*\)')
        reveal_fuel_pattern = re.compile(r'\breveal_with_fuel\s*\(\s*' + re.escape(fn_name))

        found_reveal = False
        for line in lines:
            stripped = line.split("//")[0]
            if reveal_pattern.search(stripped) or reveal_fuel_pattern.search(stripped):
                found_reveal = True
                break

        if not found_reveal:
            for i, line in enumerate(lines):
                if re.search(r'\bfn\s+' + re.escape(fn_name) + r'\b', line):
                    issues.append({
                        "line": i + 1,
                        "severity": "warning",
                        "issue": f"Function '{fn_name}' is marked #[verifier::opaque] but never revealed",
                        "fix": f"Add reveal({fn_name}) before assertions that need to see the function body"
                    })
                    break

    return issues


def run_checks(file_path: str) -> dict:
    code = read_file(file_path)
    lines = code.split("\n")

    all_issues = []

    checks = [
        check_bit_vector_spec_fn,
        check_bit_vector_arithmetic,
        check_nonlinear_arith_requires,
        check_assert_forall_implies,
        check_assume_admit,
        check_decreases_position,
        check_non_verus_keywords,
        check_integer_ring_body,
        check_verus_macro_balance,
        check_opaque_without_reveal,
    ]

    for check_fn in checks:
        try:
            issues = check_fn(code, lines)
            all_issues.extend(issues)
        except Exception as e:
            all_issues.append({
                "line": 0,
                "severity": "warning",
                "issue": f"Check {check_fn.__name__} failed: {str(e)}",
                "fix": ""
            })

    all_issues.sort(key=lambda x: x["line"])

    return {
        "file": file_path,
        "issues_found": len(all_issues),
        "issues": all_issues,
    }


def main():
    parser = argparse.ArgumentParser(description="Fast Verus syntax pre-check")
    parser.add_argument("file", help="Path to Verus .rs file")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON output")

    args = parser.parse_args()

    if not args.file.endswith(".rs"):
        print(json.dumps({"error": "Expected a .rs file"}), file=sys.stderr)
        sys.exit(1)

    try:
        result = run_checks(args.file)
    except FileNotFoundError:
        print(json.dumps({"error": f"File not found: {args.file}"}), file=sys.stderr)
        sys.exit(1)
    except Exception as e:
        print(json.dumps({"error": f"Failed to check file: {str(e)}"}), file=sys.stderr)
        sys.exit(1)

    indent = 2 if args.pretty else None
    print(json.dumps(result, indent=indent))

    sys.exit(0 if result["issues_found"] == 0 else 1)


if __name__ == "__main__":
    main()
