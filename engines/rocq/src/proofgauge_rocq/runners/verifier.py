from __future__ import annotations

import shutil
from pathlib import Path

from proofgauge_rocq.core.models import RocqProjectConfig, VerificationRecord
from proofgauge_rocq.runners.rocq_runner import run_coqc


def copy_coq_dependency(source_root: Path, dest_root: Path, dependency: Path) -> None:
    """Copy a dependency `.v` file along with any precompiled `.vo`/`.glob` artifacts."""
    source = source_root / dependency
    if not source.is_file():
        return
    destination = dest_root / dependency
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, destination)
    for suffix in (".vo", ".glob", ".vos", ".vok"):
        artifact = source.with_suffix(suffix)
        if artifact.is_file():
            shutil.copy2(artifact, destination.with_suffix(suffix))


class RocqVerifier:
    def __init__(self, project: RocqProjectConfig):
        self._project = project

    def compile_dependencies(self) -> list[VerificationRecord]:
        records: list[VerificationRecord] = []
        for target in self._project.compile_before:
            src_v = self._project.root / target
            vo = src_v.with_suffix(".vo")
            if vo.is_file() and (not src_v.is_file() or vo.stat().st_mtime >= src_v.stat().st_mtime - 1e-6):
                records.append(
                    VerificationRecord(
                        target=str(target),
                        success=True,
                        elapsed_seconds=0.0,
                        command=["cached-vo", str(vo)],
                        stderr="",
                    )
                )
            else:
                records.append(self.verify_relative(target))
        return records

    def verify_relative(self, target: Path) -> VerificationRecord:
        result = run_coqc(
            target,
            coqc_args=self._project.coqc_args,
            cwd=self._project.root,
            timeout_seconds=self._project.timeout_seconds,
        )
        return VerificationRecord(
            target=str(target),
            success=result.success,
            elapsed_seconds=result.elapsed_seconds,
            command=result.command,
            stderr=result.stderr,
        )

    def verify_absolute(self, target: Path) -> VerificationRecord:
        try:
            relative = target.relative_to(self._project.root)
            return self.verify_relative(relative)
        except ValueError:
            result = run_coqc(
                target,
                coqc_args=self._project.coqc_args,
                cwd=target.parent,
                timeout_seconds=self._project.timeout_seconds,
            )
            return VerificationRecord(
                target=str(target),
                success=result.success,
                elapsed_seconds=result.elapsed_seconds,
                command=result.command,
                stderr=result.stderr,
            )
