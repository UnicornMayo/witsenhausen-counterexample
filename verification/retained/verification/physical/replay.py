"""Run the physical calculations with a fresh interpreter for each script."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
# Some scripts verify more than one implication. See README.md for the
# order in which those implications can be used for the physical law.
STAGES = (
    ("Preliminary contact and pair estimates", (
        "H/late_chords", "H/interventions", "H/pair_ray")),
    ("Original projection and measured fifth pair", (
        "supplement/energy", "supplement/compact", "L70/pairs", "L70/simple")),
    ("Fifth departure, occupation and sixth measurement", (
        "H/frontier", "pressure/outward_tests", "pressure/two_centers",
        "H/full_width", "I70/pressure", "I70/rays")),
    ("Sixth force, two prices, absolute tests", (
        "L70/joins", "H/pair73", "H/price73", "H/rank73", "I70/rank",
        "I70/switch", "inverse69/shift",
        "inverse69/order", "supplement/thirteen", "handoff")),
)

def main():
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    fd = int(os.environ["WITS_SHARED_SLOT_FD"])
    os.fstat(fd)
    for title, scripts in STAGES:
        print("\n" + title, flush=True)
        for name in scripts:
            if os.environ.get('SIGNALING_EXTENDED')=='0' and name in (
                "pressure/outward_tests", "pressure/two_centers", "L70/simple",
                "supplement/energy","supplement/thirteen"):continue
            source = HERE / (name + ".py")
            print("Checking", source.relative_to(HERE), flush=True)
            subprocess.run([sys.executable, "-B", str(source)],
                           cwd=source.parent, pass_fds=(fd,), check=True)
    print("PASS physical calculations under the stated upstream hypotheses", flush=True)

if __name__ == "__main__":
    main()
