from __future__ import annotations

import os
import shutil
import subprocess
import threading
from contextlib import suppress
from pathlib import Path

from proofgauge_verus.core.exceptions import WorkspaceError

WORKSPACE_TEMPLATES: dict[str, str] = {
    "none": "baseline",
    "full": "full",
    "docs_only": "docs",
    "tools_only": "tools",
    "proof_maintenance": "full",
    "ver_success_first": "full",
    "ver_efficiency_first": "full",
    "maintainable_prove": "full",
}


class WorkspaceManager:
    def __init__(self, project_root: str | Path):
        self.project_root = Path(project_root)
        self.workspaces_dir = self.project_root / ".workspaces"

    def create_workspace(
        self,
        task_name: str,
        skills_config: str,
        task_file: str | Path,
    ) -> Path:
        template_name = WORKSPACE_TEMPLATES.get(skills_config)
        if not template_name:
            raise WorkspaceError(
                f"Unknown skills_config: {skills_config}. "
                f"Valid values: {list(WORKSPACE_TEMPLATES.keys())}"
            )

        template_dir = self.project_root / "workspaces" / template_name
        if not template_dir.is_dir():
            raise WorkspaceError(f"Workspace template not found: {template_dir}")

        self.workspaces_dir.mkdir(parents=True, exist_ok=True)
        tid = threading.get_ident()
        workspace = self.workspaces_dir / f"{skills_config}-{task_name}-{os.getpid()}-{tid}"
        workspace.mkdir(parents=True, exist_ok=True)

        shutil.copytree(str(template_dir), str(workspace), dirs_exist_ok=True)

        if not (workspace / ".git").is_dir():
            subprocess.run(
                ["git", "init", "-q", str(workspace)],
                capture_output=True,
                timeout=10,
            )

        task_path = Path(task_file)
        shutil.copy2(str(task_path), str(workspace / "task.rs"))

        if skills_config == "proof_maintenance":
            shutil.copy2(str(task_path), str(workspace / "original.rs"))

        vstd_index = self.project_root / "data" / "vstd_index.json"
        if vstd_index.is_file():
            data_dir = workspace / "data"
            data_dir.mkdir(parents=True, exist_ok=True)
            target = data_dir / "vstd_index.json"
            if not target.exists():
                try:
                    target.symlink_to(vstd_index.resolve())
                except OSError:
                    shutil.copy2(str(vstd_index), str(target))

        git_env = {
            **os.environ,
            "GIT_AUTHOR_NAME": "proofgauge-verus",
            "GIT_AUTHOR_EMAIL": "noreply@proofgauge-verus",
            "GIT_COMMITTER_NAME": "proofgauge-verus",
            "GIT_COMMITTER_EMAIL": "noreply@proofgauge-verus",
        }
        subprocess.run(
            ["git", "-C", str(workspace), "add", "-A"],
            capture_output=True,
            timeout=10,
        )
        subprocess.run(
            ["git", "-C", str(workspace), "commit", "-q",
             "-m", "workspace init", "--allow-empty"],
            capture_output=True,
            timeout=10,
            env=git_env,
        )

        return workspace

    def cleanup_workspace(self, workspace: Path) -> None:
        if workspace.is_dir():
            shutil.rmtree(str(workspace), ignore_errors=True)

    def cleanup_all(self) -> None:
        if self.workspaces_dir.is_dir():
            with suppress(OSError):
                self.workspaces_dir.rmdir()
