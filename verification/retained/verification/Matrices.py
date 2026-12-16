"""One four-cut measurement on the convex class of thirteen-group profiles.

Run from the manuscript root with Python 3.12 and python-flint 0.9.0.
    python3 -B verification/Matrices.py .
Alternatively, give the manuscript root as the argument from any directory.
The pinned enclosure routines are adapted on a temporary copy only. The
test certifies curvature, not existence of a phase or physical localization.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import fcntl
import os
import sys

import flint
from flint import arb as A

MANIFEST = 'verification/manifest.sha256'
DIGEST = '23bd699c16e4e30f9c81975b71ce4d4cc432784002ff14ce72cd5988fe15f5bc'


def copy_inputs(root, scratch):
    raw = (root / MANIFEST).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST, 'Unexpected enclosure package'
    dest = scratch / MANIFEST
    dest.parent.mkdir(parents=True)
    dest.write_bytes(raw)
    lines = raw.decode().splitlines()
    for line in lines:
        digest, name = line.split('  ', 1)
        data = (root / name).read_bytes()
        assert sha256(data).hexdigest() == digest, name
        out = scratch / name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
    print('PASS authenticated inputs', len(lines), DIGEST)


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def prepare(methods):
    # Cut i in zero-based source order has weight one just when its
    # adjacent group labels differ after clipping to [-2,2].
    path = methods / 'Stability.py'
    src = path.read_text()
    src = replace_once(src, 'w=z if i in (0,11) else A(orig[i+1][0][0]-orig[i][0][0])',
                       'w=one if 4<=i<8 else z')
    src = replace_once(src, "penalty=A('.01')", "penalty=A('.48')")
    src = replace_once(src, "assert (A('1.425e-22')/A('.01')).sqrt()<A('1.20e-10')",
                       "assert (A('1.425e-22')/A('.48')).sqrt()<A('1.73e-11')")
    a = src.index('    M=[[Y[min(i,j)][max(i,j)].mid()')
    src = src[:a] + '    return lam, Y\n'
    path.write_text(src)


def test_matrix(label, n, entry, floor):
    """For a symmetric enclosure use only its upper triangle.

    Every symmetric member dominates the midpoint minus the diagonal
    matrix of row sums of entry radii, by 2|xy| <= x*x+y*y. Positive
    pivots of this one lower matrix suffice. They are not eigenvalues.
    """
    size = n - 1
    B = [[entry(min(i, j), max(i, j)) for j in range(size)] for i in range(size)]
    M = [[x.mid() for x in row] for row in B]
    for i, row in enumerate(B):
        M[i][i] -= sum(x.rad() for x in row)
    pivots = []
    for i in range(size):
        p = M[i][i]
        assert p > A(floor), (label, 'pivot', i + 1, p, 'required', floor)
        pivots.append(p.lower())
        for j in range(i + 1, size):
            for k in range(j, size):
                M[j][k] -= M[i][j]*M[i][k]/p
    low = min(pivots)
    print(label, 'least pivot', low.str(12), 'at cut', pivots.index(low)+1)
    return low


def conversion(U):
    # The two positive central cuts of the symmetric 13-panel family.
    # Common.families has checked reflection of the trial data.
    X, _ = U.inputs[13]
    half = [(A(x[0]), A(x[1])) for x in X[7:9]]
    b = A('.0001')
    assert len(half) == 2 and all(q > b*v and v > 0 for q,v in half)
    def derivative_bound(t):
        return 2*sum(v*U.I.g(q+t*v) for q,v in half)
    lo = derivative_bound(b)
    hi = derivative_bound(-b)
    assert lo > A('.15237') and hi < A('.15238')
    gap = A('1.425e-22')
    assert (gap/A('.48')).sqrt() < A('1.73e-11')
    price = A('1.08459e-7')/(A('.15238')**2 + A('1.08459e-7')/A('.48'))
    assert price > A('4.67e-6') and (gap/A('4.67e-6')).sqrt() < A('5.53e-9')
    print('PASS four-cut trial speed bounds',lo.str(12),hi.str(12),'price coefficient',price.str(12))


def verify(methods):
    sys.path.insert(0, str(methods))
    import Uniform as U
    import Stability as S
    assert all(Path(mod.__file__).resolve().parent == methods for mod in (U, S))
    # Appendix F gives the fixed-trial comparison. Only the class
    # estimate needs a matrix here, using one interval per entry.
    lam, Y = S.test()
    assert lam < A('.073') and len(Y) == 12 and all(len(row) == 12 for row in Y)
    low = test_matrix('class', 13, lambda i, j: Y[i][j], '.029')
    print('PASS class central weights on cuts 5-8 centered', lam.str(12), 'least pivot', low.str(12))
    conversion(U)
    print('PASS four-cut penalty .48 throughout the measured class')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python3 -B Matrices.py [manuscript root]')
    root = Path(sys.argv[1] if len(sys.argv) == 2 else '.').resolve()
    assert flint.__version__ == '0.9.0', flint.__version__
    print('Python', sys.version.split()[0], 'python-flint', flint.__version__)
    with TemporaryDirectory(prefix='four-cut-matrices-') as tmp:
        scratch = Path(tmp).resolve()
        copy_inputs(root, scratch)
        methods = scratch / 'verification/methods'
        prepare(methods)
        with (root / 'checks/run.py').open('rb') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            os.environ['WITS_SHARED_SLOT_FD'] = str(lock.fileno())
            os.environ['SIGNALING_ROOT'] = str(scratch / 'checks')
            verify(methods)


if __name__ == '__main__':
    main()
