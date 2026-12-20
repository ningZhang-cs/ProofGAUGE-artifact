#!/usr/bin/env python3
import argparse
import json
import os
import subprocess
import sys
import time
from enum import Enum


class VerusErrorType(Enum):
    PreCondFail = "PreCondFail"
    PostCondFail = "PostCondFail"
    InvFailEnd = "InvFailEnd"
    InvFailFront = "InvFailFront"
    DecFailEnd = "DecFailEnd"
    DecFailCont = "DecFailCont"
    SplitAssertFail = "SplitAssertFail"
    AssertFail = "AssertFail"
    ArithmeticFlow = "ArithmeticFlow"
    MismatchedType = "MismatchedType"
    BitVAssertFail = "BitVAssertFail"
    TerminationFail = "TerminationFail"
    LoopNoDec = "LoopNoDec"
    MethodNotFound = "MethodNotFound"
    UnsupportedForBitVector = "UnsupportedForBitVector"
    Other = "Other"


ERROR_MESSAGE_MAP = {
    "precondition not satisfied": VerusErrorType.PreCondFail,
    "postcondition not satisfied": VerusErrorType.PostCondFail,
    "invariant not satisfied at end of loop body": VerusErrorType.InvFailEnd,
    "invariant not satisfied before loop": VerusErrorType.InvFailFront,
    "decreases not satisfied at end of loop": VerusErrorType.DecFailEnd,
    "decreases not satisfied at continue": VerusErrorType.DecFailCont,
    "split assertion failure": VerusErrorType.SplitAssertFail,
    "assertion failed": VerusErrorType.AssertFail,
    "possible arithmetic underflow/overflow": VerusErrorType.ArithmeticFlow,
    "mismatched types": VerusErrorType.MismatchedType,
    "loop must have a decreases clause": VerusErrorType.LoopNoDec,
    "bitvector assertion not satisfied": VerusErrorType.BitVAssertFail,
    "could not prove termination": VerusErrorType.TerminationFail,
    "unsupported for bit-vector": VerusErrorType.UnsupportedForBitVector,
}


def classify_error(message: str) -> VerusErrorType:
    if message in ERROR_MESSAGE_MAP:
        return ERROR_MESSAGE_MAP[message]
    if message.startswith("no method named"):
        return VerusErrorType.MethodNotFound
    for key, err_type in ERROR_MESSAGE_MAP.items():
        if key in message:
            return err_type
    return VerusErrorType.Other


def get_error_line(error_json: dict) -> int:
    spans = error_json.get("spans", [])
    if spans:
        return spans[0].get("line_start", 0)
    return 0


def get_error_trace(error_json: dict) -> str:
    spans = error_json.get("spans", [])
    trace_parts = []
    for span in spans[:3]:
        label = span.get("label", "")
        line_start = span.get("line_start", 0)
        line_end = span.get("line_end", 0)
        texts = span.get("text", [])
        code_snippet = ""
        if texts:
            code_lines = [t.get("text", "") for t in texts[:4]]
            code_snippet = "\n".join(code_lines)
        part = f"Line {line_start}"
        if line_end != line_start:
            part += f"-{line_end}"
        if label:
            part += f" ({label})"
        if code_snippet:
            part += f":\n{code_snippet}"
        trace_parts.append(part)
    return "\n---\n".join(trace_parts)


def get_span_text(error_json: dict) -> str:
    texts = []
    for span in error_json.get("spans", []):
        for t in span.get("text", []):
            texts.append(t.get("text", ""))
    return " ".join(texts)


def suggest_strategy(error_type: VerusErrorType, message: str, span_text: str) -> tuple:
    if error_type == VerusErrorType.AssertFail:
        if any(op in span_text for op in ['&', '|', '^', '<<', '>>']):
            if any(op in span_text for op in ['*', '/', '%']) or 'bit' in span_text.lower():
                return ("bit_vector: use by(bit_vector) with requires, inline spec fns",
                        "Rule 2: by(bit_vector) extra restrictions")
        if any(op in span_text for op in ['*', '/', '%']):
            return ("nonlinear_arith: use by(nonlinear_arith) with explicit requires for all variable facts",
                    "Rule 1: solver modes do NOT propagate context")
        if '=~=' in span_text or ('==' in span_text and any(t in span_text for t in ['Seq', 'Map', 'Set', 'seq', 'map', 'set'])):
            return ("extensional_equality: prove len/dom first, then elements",
                    "Pattern E: Extensional Equality")
        if 'forall' in span_text.lower() or 'forall' in message.lower():
            return ("instantiate_forall: transform to assert forall |x| ... implies ... by { }",
                    "Rule 6: use implies not ==> in assert forall")
        if 'exists' in span_text.lower() or 'exists' in message.lower():
            return ("instantiate_exists: provide witness with choose or explicit assert",
                    "Pattern C: Quantifier Instantiation")
        return ("analyze root cause: check if needs case_analysis, induction, trigger, or reveal",
                "See ERROR->STRATEGY table in verus-proof-guide")

    elif error_type == VerusErrorType.SplitAssertFail:
        return ("Split the conjunction: assert each conjunct separately, fix the failing one",
                "Split && into separate assertions to identify which part fails")

    elif error_type == VerusErrorType.PreCondFail:
        return ("Add assert for each precondition before the call; split conjunctions",
                "Split conjunction into separate assertions")

    elif error_type == VerusErrorType.PostCondFail:
        return ("Add assert for each postcondition at function end; split conjunctions",
                "Split conjunction into separate assertions")

    elif error_type == VerusErrorType.InvFailFront:
        return ("Check initial values satisfy invariant; remember loop does NOT inherit outside context",
                "Rule 4: Loop isolation")

    elif error_type == VerusErrorType.InvFailEnd:
        return ("Loop body doesn't maintain invariant; add intermediate assertions",
                "Rule 4: Loop isolation")

    elif error_type == VerusErrorType.ArithmeticFlow:
        return ("Add bounds proof before arithmetic; use as-cast or prove range",
                "Check overflow/underflow bounds")

    elif error_type == VerusErrorType.MismatchedType:
        return ("Fix type: use 'as int', 'as nat', 'as u32' etc",
                "Fix types first, then fix proof")

    elif error_type == VerusErrorType.BitVAssertFail:
        return ("Use by(bit_vector) with explicit requires; cannot use spec fn or const inside",
                "Rule 2: by(bit_vector) restrictions")

    elif error_type in (VerusErrorType.TerminationFail, VerusErrorType.DecFailEnd, VerusErrorType.DecFailCont):
        return ("Add or fix decreases clause (must be non-negative and decrease on all recursive calls)",
                "Rule 10: decreases after requires/ensures")

    elif error_type == VerusErrorType.LoopNoDec:
        return ("Add decreases clause to loop (after invariant)",
                "Rule 10: decreases position")

    elif error_type == VerusErrorType.MethodNotFound:
        return ("Check use/import statements and trait implementations",
                "")

    elif error_type == VerusErrorType.UnsupportedForBitVector:
        return ("Operation not supported in bit_vector mode; restructure the assertion",
                "Rule 2: by(bit_vector) restrictions")

    else:
        return ("Analyze error context and apply relevant pattern", "")


def find_verus_path() -> str:
    verus_path = os.environ.get("VERUS_PATH")
    if verus_path and os.path.isfile(verus_path):
        return verus_path

    common_paths = [
        os.path.expanduser("~/.verus/verus"),
        os.path.expanduser("~/verus/source/target-verus/release/verus"),
        "/usr/local/bin/verus",
    ]
    for p in common_paths:
        if os.path.isfile(p):
            return p

    import shutil
    verus_in_path = shutil.which("verus")
    if verus_in_path:
        return verus_in_path

    return None


def run_verus(file_path: str, verus_path: str, rlimit: int = 250, max_errors: int = 5, timeout_secs: int = 90) -> dict:
    start_time = time.time()

    cmd = [
        verus_path,
        "--multiple-errors", str(max_errors),
        "--output-json",
        "--error-format=json",
        "--time",
        file_path,
        "--rlimit", str(rlimit),
    ]

    result = {
        "success": False,
        "verified": 0,
        "errors": 0,
        "verus_errors": 0,
        "compilation_error": False,
        "timeout": False,
        "time_seconds": 0,
        "times_ms": None,
        "error_details": [],
    }

    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=timeout_secs
        )

        elapsed = time.time() - start_time
        result["time_seconds"] = round(elapsed, 2)

        verus_result = None
        try:
            verus_result = json.loads(proc.stdout)
        except json.JSONDecodeError:
            result["compilation_error"] = True

        if verus_result:
            vr = verus_result.get("verification-results", {})
            result["verified"] = vr.get("verified", 0)
            result["errors"] = vr.get("errors", 0)
            result["success"] = vr.get("success", False) and proc.returncode == 0

            if result["verified"] == 0 and result["errors"] == 0:
                result["compilation_error"] = True

            times_ms = verus_result.get("times-ms")
            if times_ms:
                result["times_ms"] = times_ms
        else:
            result["compilation_error"] = True

        error_details = []
        for line in proc.stderr.split("\n"):
            if not line.strip():
                continue
            try:
                err = json.loads(line)
            except json.JSONDecodeError:
                continue

            if not isinstance(err, dict):
                continue

            if err.get("level") != "error":
                continue

            msg = err.get("message", "")
            if "aborting due to" in msg:
                continue

            error_type = classify_error(msg)
            error_line = get_error_line(err)
            trace = get_error_trace(err)
            span_text = get_span_text(err)

            strategy, rule = suggest_strategy(error_type, msg, span_text)

            error_details.append({
                "type": error_type.value,
                "message": msg,
                "line": error_line,
                "trace": trace,
                "suggested_strategy": strategy,
                "relevant_rule": rule,
            })

        result["error_details"] = error_details
        result["verus_errors"] = len(error_details)

        if error_details:
            result["success"] = False

    except subprocess.TimeoutExpired:
        elapsed = time.time() - start_time
        result["time_seconds"] = round(elapsed, 2)
        result["timeout"] = True
        result["errors"] = 999

    except FileNotFoundError:
        result["compilation_error"] = True
        result["error_details"] = [{
            "type": "Other",
            "message": f"Verus binary not found at: {verus_path}",
            "line": 0,
            "trace": "",
            "suggested_strategy": "Set VERUS_PATH environment variable or use --verus-path",
            "relevant_rule": "",
        }]

    return result


def main():
    parser = argparse.ArgumentParser(description="Enhanced Verus verification with strategy recommendations")
    parser.add_argument("file", help="Path to Verus .rs file")
    parser.add_argument("--verus-path", default=None, help="Path to verus binary")
    parser.add_argument("--rlimit", type=int, default=250, help="Resource limit for solver (default: 250)")
    parser.add_argument("--max-errors", type=int, default=5, help="Max errors to report (default: 5)")
    parser.add_argument("--timeout", type=int, default=90, help="Timeout in seconds (default: 90)")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON output")

    args = parser.parse_args()

    verus_path = args.verus_path or find_verus_path()
    if not verus_path:
        print(json.dumps({
            "success": False,
            "error": "Verus binary not found. Set VERUS_PATH env var or use --verus-path"
        }), file=sys.stderr)
        sys.exit(1)

    if not os.path.isfile(args.file):
        print(json.dumps({
            "success": False,
            "error": f"File not found: {args.file}"
        }), file=sys.stderr)
        sys.exit(1)

    result = run_verus(args.file, verus_path, args.rlimit, args.max_errors, args.timeout)

    indent = 2 if args.pretty else None
    print(json.dumps(result, indent=indent))

    sys.exit(0 if result["success"] else 1)


if __name__ == "__main__":
    main()
