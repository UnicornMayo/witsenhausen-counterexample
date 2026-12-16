"""From the project root run python3 -B verification/central/Run.py."""
from pathlib import Path
import subprocess
import sys

import flint

if not __debug__:
    raise RuntimeError("Enable assertions for the interval proof")
here = Path(__file__).resolve().parent
print("python-flint", flint.__version__, flush=True)
for name in ("Constants", "Panels", "Path"):
    print("\n==", name, flush=True)
    subprocess.run([sys.executable, "-B", name + ".py", "5"], cwd=here, check=True)
print("PASS fixed-trial comparison on the three ranges of Appendix F")
