"""Independent scalar cross-check of the near formulas in ../Rays.py.
Requires only python-flint and reads the file without starting its outer search.
"""

from pathlib import Path
import sys, runpy, hashlib
from flint import arb as A, ctx

path = Path(__file__).resolve().parent.parent / "Rays.py"
print("Rays.py", hashlib.sha256(path.read_bytes()).hexdigest())
sys.argv = [str(path), "--alternate"]
obj = runpy.run_path(str(path))
fn = obj["near_coeff"]
state = fn.__globals__
assert not state["__name__"] == "__main__"


def row(s):
    return tuple(A(v) for v in s.split())


q = lambda x: (x / A(50).sqrt()).erfc() / 2
Q = lambda x: (x / A(2).sqrt()).erfc() / 2
phi0 = 1 / (2 * A.pi()).sqrt()
t, b, l, h, r, s, c = row("48.78 44.608654 .0241 .325 .000000263 5.5 .65")
V5, H5, l5, A5 = row(".00048 .34 .0313 .00046")
aa = A("1.69")
assert (1 - (l5 * aa + A(".0005")) / 3) * (aa - H5 / 2) ** 2 > 1
assert 2 * (1 - (l5 * 7 + A(".0005")) / 3) - l5 * 7 / 3 > 0
assert A("1.5") ** 2 * Q(A(4)) < A(".000072")
# Independent composite 32-node Gauss-Legendre check. Complex disks of radius
# 0.10 give half-radius 0.05 on the real panels. Integrands have modulus <350.
assert (A(".873")).cos() > A(".6")
assert r + A(".000532") * A("7.1") ** 2 * (l * A("7.1")).exp() / 2 < A(".017")
assert A5 * ((1 + (l5 * A("7.1") + A(".0005")) / 3) * A("7.3") ** 2 / 2 + A(".5")) < A(
    ".016"
)
assert (
    A("8.73")
    + V5 * (V5 / 2).exp() * (l5 / 2 + ((A("7.1") * H5).exp() + 1) / H5)
    + A(".000532") * A("7.3")
    < 9
)
assert (9 * A("1.016") / A(".984")) ** 2 * phi0 * A(".005").exp() * A("7.34") < 350
error = 4 * A("5.2") * 350 / 2**64
nodes = [A.legendre_p_root(32, i, weight=True) for i in range(32)]
z = A(".24")
points = []
for j in range(52):
    for x, wt in nodes:
        y = -7 + (2 * j + 1 + x) / 20
        w = wt / 20 * phi0 * (-((y - z) ** 2) / 2).exp()
        points.append((y, w))
cuts = (
    [A("44.594699")]
    + [
        b + A(z) / 1000000
        for z in (
            -2000,
            -1000,
            -500,
            -200,
            -100,
            0,
            *range(20, 401, 20),
            500,
            600,
            800,
            1200,
            2000,
            4000,
        )
    ]
    + [A("44.625")]
)
for params in (
    "35.89966 35.89985 40.3685 40.3748 31.972106 .000532",
    "35.899749 35.899757 40.37154 40.37179 31.9720972 .00035",
):
    v0, v1, R0, R1, T1, V = row(params)
    L = ((q(T1) - q(R0)) / (q(R0) - q(t))).log().lower()

    def drift(z):
        j = ((z * h).exp() - 1) / h
        m = ((z * s).exp() - 1) / z if z != 0 else s
        return (
            (V / 2).exp()
            * (l + r * (1 + l + (1 + l + s) * m * phi0) + V * (j + l * (j - z) / h))
            - l
            + l * Q(s - z)
        )

    u, v = drift(A(0)), drift(c)
    assert drift(A("1.5")) < A(".003")
    state.update(v0=v0, v1=v1, V=V, L=L, j0=u, j1=v)
    assert state["drift"](A(0)).overlaps(u) and state["drift"](c).overlaps(v)
    print("drift affine chord", u.str(12), ((v - u) / c).str(12))
    assert Q(A("1.8")) * 18 * (V / 2).exp() * (V * l / 2 + r) + c * c * Q(s - c) < A(
        "5e-6"
    )
    for low, up in zip(cuts, cuts[1:]):
        d0 = low - v1
        d1 = up - v0
        assert A("1.69") < d0 - 7 and d1 < A("8.73")
        a0 = a1 = a2 = A(0)
        for y, wt in points:
            j = V5 * (V5 / 2).exp() * (l5 / 2 + ((H5 * (d1 + y)).exp() - 1) / H5)
            ex = (
                1
                + A5
                * ((1 - (l5 * (d0 + y) + A(".0005")) / 3) * (d0 + y - H5 / 2) ** 2 - 1)
                / 2
            )
            den = (d1 * (y + d1 / 2) - L).exp() * (
                1 + r + V * y * y * (-l * y).exp() / 2
            )
            U = (d0 - j + V * (y - A(".2"))) * ex / (den + ex)
            a0 += wt * U * U * (1 - (y - z) * z)
            a1 += wt * (2 * U * (1 - (y - z) * z) + U * U * (y - z))
            a2 += wt * (2 * U * (y - z))
        direct = (a0 - A("5e-6"), 2 * u - a1, 1 + a2 - 2 * (v - u) / c)
        for alternate in [False, True]:
            state["alternate"] = alternate
            values = fn(up, low)
            assert all(abs(x - y) < 4 * error for x, y in zip(values, direct)), (
                alternate,
                values,
                direct,
            )
    print(
        "matched both methods on",
        len(cuts) - 1,
        "cells, error below",
        (4 * error).str(10),
    )
