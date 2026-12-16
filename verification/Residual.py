"""3479729, two conditional estimates from the retained cost.
The sixth mean discrepancies on both wings are reserved separately.
Usage: python3 -B Residual.py [verification/price/I67/data]
"""

from pathlib import Path
import sys, hashlib, json
from fractions import Fraction as F
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 384
data = (
    Path(sys.argv[1])
    if len(sys.argv) > 1
    else Path(__file__).resolve().parent
    / "retained"
    / "verification"
    / "price"
    / "I67"
    / "data"
)


def read(name, digest):
    b = (data / name).read_bytes()
    assert hashlib.sha256(b).hexdigest() == digest
    return json.loads(b)


src = read(
    "base.json", "0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41"
)
vel = read(
    "motion.json", "b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc"
)
X = list(map(A, src["cuts"]))
U = [list(map(A, c["coefficients"])) for c in src["pieces"]]
C = list(map(A, vel["cuts"]))
V = [list(map(A, c)) for c in vel["cs"]]
g = lambda x: (-x * x / 50).exp() / (50 * A.pi()).sqrt()
q = lambda x: (x / A(50).sqrt()).erfc() / 2


def nums(s):
    return tuple(map(A, s.split()))


k, w, a, t = nums("1.08459e-7 .00025 .04 48.78")
for i in (13, 14, 15):
    assert all(F(src["cuts"][j]) == -F(src["cuts"][19 - j]) for j in [i, i + 1])
    assert all(
        F(x) == (-1) ** (j + 1) * F(y)
        for j, (x, y) in enumerate(
            zip(
                src["pieces"][i]["coefficients"],
                src["pieces"][18 - i]["coefficients"],
                strict=True,
            )
        )
    )
    assert sum(map(abs, V[i - 9])) < A("1.4")
for i in (14, 15):
    assert abs(C[i - 10]) < A("1.34")
    assert sum(map(abs, U[i][1:])) < A(".14")


# Centered conditional moments of the trial at phase zero. On panel 15
# the integration stops at t but the Legendre coordinate is unchanged.
def baseline(i):
    l = X[i]
    r = X[i + 1] if i == 14 else t
    assert 0 < l < r < 49
    if i == 15:
        assert r < X[i + 1]
    mid = (X[i + 1] + l) / 2
    half = (X[i + 1] - l) / 2
    n = len(U[i])
    M = [q(l) - q(r), 25 * (g(l) - g(r))]
    for j in range(2, 2 * n - 1):
        M.append(25 * ((j - 1) * M[j - 2] + l ** (j - 1) * g(l) - r ** (j - 1) * g(r)))
    P = [A(1)] + [A(0)] * (n - 1)
    H = [A(0)] * n
    poly = [A(0)] * n
    for j, c in enumerate(U[i]):
        poly = [x + c * y for x, y in zip(poly, P)]
        Z = [(x - mid * y) / half for x, y in zip([A(0)] + P[:-1], P)]
        P, H = [((2 * j + 1) * x - j * y) / (j + 1) for x, y in zip(Z, H)], P
    mu = sum(x * y for x, y in zip(poly, M)) / M[0]
    poly[0] -= mu
    var = (
        sum(u * v * M[j + l] for j, u in enumerate(poly) for l, v in enumerate(poly))
        / M[0]
    )
    print("trial", i, "mean", mu.str(17), "variance", var.str(15))
    return mu, var.sqrt()


v0, s5 = baseline(14)
b0, s6 = baseline(15)


def check(row):
    E, Rmin, Rmax, Tmax, vmin, vmax = nums(row)
    B = (E / k).sqrt()
    assert B < A("3.7e-8")
    print("budget", E.str(8), "phase below", B.str(12))
    for i, lo, hi in ((14, None, Tmax), (15, Rmin, Rmax)):
        x = X[i]
        d = abs(C[i - 10]) * B
        assert 0 < x - d < x + d < hi < 49
        jump = (
            sum((-1) ** j * c for j, c in enumerate(U[i]))
            - sum(U[i - 1])
            - A("2.8") * B
        )
        assert jump > 7
        f = (E * g(x - d) / (A(".08") * a * jump)).sqrt()
        assert q(x + d) - q(hi) > f
        if lo is not None:
            assert q(lo) - q(x - d) > f
    D = 49 * A("1.34") * B / 25
    shift = A("1.4") * B
    change = shift + A(".14") * ((2 * D).exp() - 1)
    assert A("44.608653") < b0 - change < b0 + change < A("44.608655")
    print("trial mean change below", change.str(12))
    err = (E / (w * (q(Tmax) - q(Rmin)))).sqrt()
    print("fifth mean", (v0 - change - err).str(16), (v0 + change + err).str(16))
    assert vmin < v0 - change - err < v0 + change + err < vmax
    smin = (-D).exp() * s5 - shift - err
    smax = D.exp() * s5 + shift + err
    print("fifth variance", (smin * smin).str(13), (smax * smax).str(13))
    assert 0 < smin and A(".00046") < smin * smin < smax * smax < A(".00048")
    if E < A("1e-24"):
        e6 = (E / (w * (q(Rmax) - q(t)))).sqrt()
        upper = (D.exp() * s6 + shift + e6) ** 2
        print("sixth variance below", upper.str(13))
        assert upper < A(".00035")


check("1.425e-22 40.3685 40.3748 31.972106 35.89966 35.89985")
check("2e-25 40.37154 40.37179 31.9720972 35.899749 35.899757")
print("PASS both budgets, both reflected wings")
