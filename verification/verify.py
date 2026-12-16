"""Replay the arithmetic. No command turns the analytic inputs into formal proofs."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def verify_digest(path):
    count = 0
    for record in path.read_text().splitlines():
        digest, name = record.split("  ", 1)
        root = path.parent if path.name == "SHA256SUMS" else path.parent.parent
        source = (root / name).resolve()
        if (
            not source.is_relative_to(root)
            or hashlib.sha256(source.read_bytes()).hexdigest() != digest
        ):
            raise RuntimeError(f"Checksum mismatch for {name}")
        count += 1
    print(f"PASS {count} files in {path.relative_to(ROOT)}", flush=True)


def run(folder, *command):
    print("Running", folder.relative_to(ROOT), *command, flush=True)
    subprocess.run(
        command,
        cwd=folder,
        check=True,
        env=dict(os.environ, PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE="1"),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "route",
        choices=(
            "integrity",
            "current",
            "retained",
            "tails",
            "alternate",
            "localization",
            "full",
        ),
    )
    route = parser.parse_args().route
    verify_digest(ROOT / "SHA256SUMS")
    archive = ROOT / "retained"
    for name in ("manifest.sha256", "additional.sha256"):
        verify_digest(archive / "verification" / name)
    if route == "integrity":
        return
    import flint

    if not __debug__ or sys.version_info[:2] != (3, 12) or flint.__version__ != "0.9.0":
        raise SystemExit("Use Python 3.12 and python-flint 0.9.0 without -O.")
    python = (sys.executable, "-B")
    if route in ("current", "full"):
        run(ROOT / "current", "sh", "checks/run.sh")
    if route in ("retained", "full"):
        run(archive, *python, "checks/run.py", "--value")
        run(archive, *python, "verification/Phase.py", ".")
        run(archive, *python, "verification/continuation/Continue.py")
        run(archive, *python, "verification/central/Run.py")
        run(archive, *python, "verification/Applications.py")
    if route in ("tails", "alternate", "full"):
        run(ROOT, *python, "Residual.py")
        if route != "alternate":
            run(ROOT, *python, "Rays.py")
        if route != "tails":
            run(ROOT, *python, "Rays.py", "--alternate")
    if route in ("localization", "full"):
        sub = ROOT / "localization"
        for program in ("mask", "initial", "outer", "measure"):
            run(sub / "H63", *python, program + ".py")
        for group, program in (
            ("H63", "early_check.py"),
            ("kernel", "Audit.py"),
            ("moments", "Proof.py"),
            ("phase", "Replay.py"),
        ):
            run(sub / group, *python, program, str(archive))
        run(sub, *python, "Joint.py")
        run(sub, *python, "Joint.py", "--wide")
        run(sub, *python, "Transition.py")
        run(ROOT / "independent" / "checks" / "retained", *python, "bridge.py")
    if route == "full":
        for checker in ("KappaAudit.py", "NearAudit.py", "Witness.py"):
            run(ROOT, *python, "audit/" + checker)
    print("PASS arithmetic for", route)
    print(
        "Analytic assumptions and proof dependencies are specified in Localization.pdf and Proof.pdf."
    )


if __name__ == "__main__":
    main()
