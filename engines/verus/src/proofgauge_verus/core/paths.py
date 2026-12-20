from pathlib import Path


def engine_root() -> Path:
    source_root = Path(__file__).resolve().parents[3]
    if (source_root / "src" / "proofgauge_verus").is_dir():
        return source_root
    for parent in (Path.cwd(), *Path.cwd().parents):
        for root in (parent / "engines" / "verus", parent):
            if (root / "src" / "proofgauge_verus").is_dir():
                return root
    raise FileNotFoundError("Run this command from a ProofGAUGE checkout.")
