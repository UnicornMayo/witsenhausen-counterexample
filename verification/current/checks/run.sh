#!/bin/sh
# Reproduce the three numerical comparisons using Python 3.12 and python-flint 0.9.0.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
export PYTHON=$(command -v "${PYTHON:-python3}")
"$PYTHON" -B -c 'import flint; assert __debug__ and flint.__version__=="0.9.0"'
echo "Feasible policy"
"$PYTHON" -B "$here/Upper.py"
echo "Appendix C"
"$PYTHON" -B "$here/Path.py"
echo "Appendix E"
"$PYTHON" -B "$here/Appendix_E_guarantee.py"
"$PYTHON" -B - <<'PY'
from fractions import Fraction as Q
lower = Q('.16691') - 2*Q('.78e-6') + Q('2.968e-6')
upper = Q('.166922310095540648')
assert Q('.166922310095540647682618268095951') < upper < Q('.16692231009566')
assert lower == Q('.166911408') and lower > Q('.1669')
assert upper - lower < Q('.000010903')
print("Given the analytic comparisons, 0.166911408 <= J* < 0.166922310095540648")
print("PASS")
PY
