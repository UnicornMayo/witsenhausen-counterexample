"""Independent recombination at the two reported worst cells.
Imports the existing coefficient routines, but does not call solve or terms.
"""

import sys
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import Rays as P
from flint import arb as A, ctx

ctx.prec = 192


def ra(x):
    return A(x.numerator) / x.denominator


def q(x):
    return (ra(x) / A(50).sqrt()).erfc() / 2


def g(x):
    return (-ra(x * x) / 50).exp() / (50 * A.pi()).sqrt()


def moments(l, h):
    M = q(l) - q(h)
    return M, 25 * (g(l) - g(h)), 25 * (M + ra(l) * g(l) - ra(h) * g(h))


def check(n, loc, row, expected):
    P.v0, P.v1, P.R0, P.R1, P.T1, P.V = map(A, row.split())
    P.L = ((P.q(P.T1) - P.q(P.R0)) / (P.q(P.R0) - P.q(P.t))).log().lower()
    P.j0, P.j1 = P.drift(A(0)), P.drift(A(".65"))
    base = F("44.608654")
    m = P.q(P.R1) - P.q(P.t)
    step = F(1, 20 if n == 25 else 40)

    @lru_cache(None)
    def nodal(i):
        values = P.support_at(ra(i * step) - P.V / 2, P.V, A(".325"))
        assert all(v > 0 and v.is_finite() for v in values)
        return values

    left = F(loc)
    right = left + F(1, 25 * n)
    edge = F("49.44")
    t = F("48.78")
    lo = base + F(".00016")
    hi = base + F(".00018")
    I, K, J = P.near_coeff(ra(hi), ra(lo))
    a = A(".04")
    # Relative-coordinate moments for the integrated near parabola.
    m0, m1, m2 = moments(t, left)
    v1 = m1 - ra(hi) * m0
    v2 = m2 - 2 * ra(hi) * m1 + ra(hi * hi) * m0
    near = (
        a * v2 + I * m0 - (4 * a * a * v2 + 4 * a * K * v1 + K * K * m0) / (4 * (a + J))
    )
    nearpoint = (
        a * ra((left - hi) ** 2) + I - (2 * a * ra(left - hi) + K) ** 2 / (4 * (a + J))
    )
    gain = A(".00025") * m * ra((lo - F("44.608655")) ** 2)
    breaks = [right] + [edge + F(j, 25) for j in range(125)]
    assert breaks[-1] == F("54.4")
    records = []
    for x, y in zip(breaks, breaks[1:]):
        w = max(F(".06"), 1 - F(".21") * ((x + y) / 2 - F("49.44")))
        records.append((x, y, w))
    a0 = records[0][2]
    Z = sum(ra(w) * (q(x) - q(y)) for x, y, w in records) + ra(a0) * (
        q(left) - q(right)
    )

    def best(l, h, x, y, w, bridge):
        k = ra(w) * m / Z
        i = int(float(k.log() / ra(step)))
        r0, r1 = ra(i * step).exp(), ra((i + 1) * step).exp()
        assert r0 < k < r1
        mean = h if bridge else None
        if not bridge:
            mass, mx, _ = moments(l, h)
            if h == l:
                return A(0)
            mean = mx / mass
        else:
            mean = ra(mean)
        vals = [A(0)]
        trial = int(float((A(".36") - A(".07") * (ra((x + y) / 2) - A("49.44"))) * 200))
        for j in range(69):
            if (
                abs(76 - j - trial) > 4
                and not (trial < 4 and j == 68)
                and not (trial > 80 and j == 0)
            ):
                continue
            alpha = A(76 - j) / 200
            B = ((r1 - k) * nodal(i)[j] + (k - r0) * nodal(i + 1)[j]) / (r1 - r0)
            v = B - alpha**2 / (4 * a)
            if v - alpha * ra(l - base) < A("1.16"):
                vals.append((v - alpha * (mean - ra(base))).lower())
        return max(vals) if bridge else mass * max(vals)

    p = best(left, right, *records[0], True)
    far = sum(best(x, y, x, y, w, False) for x, y, w in records)
    bridge = (q(left) - q(right)) * min(p, nearpoint.lower())
    total = 2 * (near + gain + bridge + far)
    print(
        "N",
        n,
        "L",
        loc,
        "total",
        total.str(24),
        "match",
        abs(total - A(expected)) < A("1e-39"),
        flush=True,
    )
    assert abs(total - A(expected)) < A("1e-39")


check(
    25,
    "49.4368",
    "35.89966 35.89985 40.3685 40.3748 31.972106 .000532",
    "1.423195697609616525e-22",
)
check(
    100,
    "49.438",
    "35.899749 35.899757 40.37154 40.37179 31.9720972 .00035",
    "1.423663934053969317e-22",
)
