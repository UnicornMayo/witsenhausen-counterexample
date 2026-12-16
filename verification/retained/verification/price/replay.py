"""Reproduce the two restricted-price tests and the separate feasible upper."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
CHECKS = PROJECT / "checks"
DATA = HERE / "I67" / "data"


def compare_inputs():
    # The compact checks, both matrix programs and the first comparison
    # must all refer to the same decimal data.
    for name in ("base.json", "motion.json"):
        data = (DATA / name).read_bytes()
        for sub in ("I67", "strict"):
            assert (CHECKS / "proof" / sub / "data" / name).read_bytes() == data, (sub, name)
    trial = PROJECT / "proof" / "Ordinary-lower" / "match" / "trial.json"
    assert (DATA / "trial.json").read_bytes() == trial.read_bytes()
    for sub in ("I67", "strict"):
        assert (HERE / "I67/model67.py").read_bytes() == (CHECKS / "proof" / sub / "model67.py").read_bytes()
    for name in ("I67/price67.py", "I67/cert67.py", "strict/matrix67.py"):
        assert (HERE / name).read_bytes() == (CHECKS / "proof" / name).read_bytes(), name
    print("PASS common trial data and shared routines", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    if "WITS_SHARED_SLOT_FD" not in os.environ:
        raise SystemExit("Use the project verification driver.")
    fd = int(os.environ["WITS_SHARED_SLOT_FD"])
    os.fstat(fd)
    compare_inputs()
    env = dict(os.environ, SIGNALING_ROOT=str(CHECKS))
    # The three strict programs use the identical I67 model and data.
    paths = [str(HERE / "I67")]
    if env.get("PYTHONPATH"):
        paths.append(env["PYTHONPATH"])
    env["PYTHONPATH"] = os.pathsep.join(paths)
    for name in (
        "I67/fractions64.py", "I67/interface67.py", "strict/interface67.py",
        "I67/matrix67.py", "strict/matrix67.py", "I67/cert67.py",
        "I67/upper67.py", "strict/upper67.py",
        "matrix_rebuild.py", "independent.py",
    ):
        if os.environ.get("SIGNALING_EXTENDED")=="0" and name not in (
                "I67/fractions64.py",
                "strict/upper67.py"):continue
        script = HERE / name
        print("\nChecking price/" + name, flush=True)
        subprocess.run([sys.executable, "-B", str(script)], cwd=script.parent,
                       env=env, pass_fds=(fd,), check=True)
    print("PASS retained interfaces and feasible upper", flush=True)


if __name__ == "__main__":
    main()
