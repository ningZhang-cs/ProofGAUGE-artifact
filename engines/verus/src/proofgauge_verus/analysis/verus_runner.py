from __future__ import annotations

import json
import os
import subprocess
import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from proofgauge_verus.core.exceptions import VerusNotFoundError

_VERIFIER_LIMIT = max(1, int(os.environ.get("PROOFGAUGE_VERIFIER_CONCURRENCY", "14")))
_VERIFIER_SEMAPHORE = threading.BoundedSemaphore(_VERIFIER_LIMIT)


@dataclass
class VerusTiming:
    total_ms: int = 0
    smt_init_ms: int = 0
    smt_run_ms: int = 0
    rlimit_count: int = 0
    per_function: list[dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_ms": self.total_ms,
            "smt_init_ms": self.smt_init_ms,
            "smt_run_ms": self.smt_run_ms,
            "rlimit_count": self.rlimit_count,
            "per_function": self.per_function,
        }


@dataclass
class VerusResult:
    verified: bool = False
    verified_count: int = 0
    error_count: int = 0
    verus_error_count: int = 0
    compilation_error: bool = False
    timeout: bool = False
    error_types: list[str] = field(default_factory=list)
    timing: VerusTiming = field(default_factory=VerusTiming)

    def to_dict(self) -> dict[str, Any]:
        return {
            "verified": self.verified,
            "verified_count": self.verified_count,
            "error_count": self.error_count,
            "verus_error_count": self.verus_error_count,
            "compilation_error": self.compilation_error,
            "timeout": self.timeout,
            "error_types": self.error_types,
            "timing": self.timing.to_dict(),
        }


class VerusRunner:
    def __init__(self, verus_path: str | None = None, timeout: int = 90):
        self.verus_path = verus_path or os.environ.get("VERUS_PATH", "verus")
        self.default_timeout = timeout

    def find_verus(self, search_root: str | None = None) -> str:
        import platform
        import shutil
        import sys

        if os.path.isfile(self.verus_path):
            return os.path.abspath(self.verus_path)

        candidates: list[str] = []
        which_result = shutil.which("verus")
        if which_result:
            candidates.append(which_result)

        if search_root:
            root = Path(search_root)
            repo_root = root.parent.parent if root.name == "verus" and root.parent.name == "engines" else root
            plat_dirs: list[str] = []
            if sys.platform.startswith("linux"):
                plat_dirs = ["verus-x86-linux", "verus-compiler/source/target/release"]
            elif sys.platform == "darwin":
                if platform.machine().lower() in {"arm64", "aarch64"}:
                    plat_dirs = ["verus-arm64-macos", "verus-x86-macos", "verus-compiler/source/target/release"]
                else:
                    plat_dirs = ["verus-x86-macos", "verus-arm64-macos", "verus-compiler/source/target/release"]
            else:
                plat_dirs = ["verus-x86-linux", "verus-arm64-macos", "verus-x86-macos", "verus-compiler/source/target/release"]

            for rel in plat_dirs:
                candidates.extend([
                    str(repo_root / "third_party" / rel / "verus"),
                    str(repo_root / rel / "verus"),
                    str(root / ".." / rel / "verus"),
                ])

        for candidate in candidates:
            resolved = str(Path(candidate).resolve())
            if os.path.isfile(resolved):
                self.verus_path = resolved
                return resolved

        raise VerusNotFoundError(
            f"Verus binary not found at '{self.verus_path}'. "
            f"Set VERUS_PATH or pass --verus-path."
        )

    def verify(self, task_path: str, timeout: int | None = None) -> VerusResult:
        timeout = timeout or self.default_timeout
        result = VerusResult()

        if not os.path.isfile(task_path):
            result.compilation_error = True
            return result

        cmd = [
            self.verus_path,
            "--output-json",
            "--error-format=json",
            "--time",
            task_path,
        ]

        try:
            with _VERIFIER_SEMAPHORE:
                proc = subprocess.run(
                    cmd,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                )
            result = self._parse_verus_output(proc)
        except subprocess.TimeoutExpired:
            result.timeout = True
        except FileNotFoundError:
            result.compilation_error = True
            result.error_types = [f"Verus binary not found: {self.verus_path}"]

        return result

    @staticmethod
    def _parse_timing(times_ms: dict[str, Any]) -> VerusTiming:
        if not times_ms:
            return VerusTiming()

        smt = times_ms.get("smt", {})
        if not isinstance(smt, dict):
            smt = {}

        timing = VerusTiming(
            total_ms=int(times_ms.get("total", 0)),
            smt_init_ms=int(smt.get("smt-init", smt.get("smt_init", 0))),
            smt_run_ms=int(smt.get("smt-run", smt.get("smt_run", 0))),
            rlimit_count=int(smt.get("rlimit-run", smt.get("rlimit-count",
                             smt.get("rlimit_count", 0)))),
        )

        module_times = smt.get(
            "smt-run-module-times",
            smt.get("smt_run_module_times", []),
        )
        per_function: list[dict[str, Any]] = []

        if isinstance(module_times, list):
            for entry in module_times:
                if isinstance(entry, dict):
                    time_ms = entry.get("time-ms", entry.get("time_ms", 0))
                    rlimit = entry.get("rlimit-count", entry.get("rlimit", 0))
                    per_function.append({
                        "module": entry.get("module", ""),
                        "function": entry.get(
                            "function", entry.get("fun", "")
                        ),
                        "time_ms": int(time_ms),
                        "rlimit": int(rlimit),
                        "success": entry.get(
                            "success", entry.get("verified", True)
                        ),
                    })
        elif isinstance(module_times, dict):
            for module_name, funcs in module_times.items():
                if isinstance(funcs, list):
                    for func_entry in funcs:
                        if isinstance(func_entry, dict):
                            t_ms = func_entry.get(
                                "time-ms", func_entry.get("time_ms", 0)
                            )
                            rl = func_entry.get(
                                "rlimit-count", func_entry.get("rlimit", 0)
                            )
                            ok = func_entry.get(
                                "success", func_entry.get("verified", True)
                            )
                            per_function.append({
                                "module": module_name,
                                "function": func_entry.get(
                                    "function", func_entry.get("fun", "")
                                ),
                                "time_ms": int(t_ms),
                                "rlimit": int(rl),
                                "success": ok,
                            })

        timing.per_function = per_function
        return timing

    def _parse_verus_output(self, proc: subprocess.CompletedProcess[str]) -> VerusResult:
        result = VerusResult()

        stdout_text = proc.stdout.strip()
        verus_result = None
        for block in stdout_text.split("\n\n"):
            block = block.strip()
            if block.startswith("{"):
                try:
                    verus_result = json.loads(block)
                except json.JSONDecodeError:
                    continue

        if verus_result:
            vr = verus_result.get("verification-results", {})
            result.verified_count = vr.get("verified", 0)
            result.error_count = vr.get("errors", 0)
            result.verified = vr.get("success", False) and proc.returncode == 0

            result.timing = self._parse_timing(verus_result.get("times-ms", {}))
        else:
            result.compilation_error = True

        error_types: list[str] = []
        for line in proc.stderr.split("\n"):
            if not line.strip():
                continue
            try:
                err = json.loads(line)
                if isinstance(err, dict) and err.get("level") == "error":
                    msg = err.get("message", "")
                    if "aborting due to" not in msg:
                        error_types.append(msg)
            except json.JSONDecodeError:
                continue

        result.error_types = error_types
        result.verus_error_count = len(error_types)

        return result
