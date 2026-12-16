"""Two-pass exterior estimate. Read Proof.pdf for the analytic inputs.

Run Residual.py first. By default use the manuscript's heat expansion and
Arb integration. --alternate uses finite Gaussian tails and Taylor quadrature.
The cut, panel, and retained-cost estimates are mathematical assumptions.
"""

import sys
from pathlib import Path
from bisect import bisect_right
from math import comb
import flint
from flint import arb as A, acb, ctx, arb_series as Series

if not __debug__ or flint.__version__ != "0.9.0":
    raise RuntimeError("Use python-flint 0.9.0 without -O")
if sys.argv[1:] not in ([], ["--alternate"]):
    raise SystemExit("Usage: python3 -B Rays.py [--alternate]")
alternate = "--alternate" in sys.argv
ctx.prec = 224 if alternate else 192
a, t, u, b, LIM = map(A, ".04 48.78 48.80 44.608654 1.5".split())
retained = A(".16692231009554064768247581")
ceiling = A(".166922310095540647682618268095951")
floor = A(".166922310095540647682618176")
assert ceiling - retained < A("1.425e-22")
assert ceiling - floor < A("9.21e-26")


def q(x):
    return (x / A(50).sqrt()).erfc() / 2


def g(x):
    return (-x * x / 50).exp() / (50 * A.pi()).sqrt()


def moments(l, h):
    n = q(l) - q(h)
    return (n, 25 * (g(l) - g(h)), 25 * (n + l * g(l) - h * g(h)))


def Q(x):
    return (x / A(2).sqrt()).erfc() / 2


def phi(x):
    return (-x * x / 2).exp() / (2 * A.pi()).sqrt()


def J(y, lo, hi, v):
    return v * (v / 2).exp() * (lo / 2 + ((hi * y).exp() - 1) / hi)


def nums(x):
    return tuple(map(A, x.split()))


# Independent one-dimensional Taylor integration for the two posterior moments.
order = 18
ctx.cap = order + 1


def integrate(f, l, h, n):
    # For fixed center x, S_j=[s^j]f(x+s). The interval evaluation at all
    # x in one cell bounds the coefficient in the Taylor-Lagrange remainder.
    half = (h - l) / A(2 * n)
    total = A(0)
    for i in range(n):
        x = l + (2 * i + 1) * half
        p = f(Series([x, A(1)], prec=order + 1))
        r = f(Series([x + A(0, half), A(1)], prec=order + 1))[order]
        mid = sum(p[j] * half**j / (j + 1) for j in range(0, order, 2))
        total += mid + A(0, abs(r).upper() * half**order / (order + 1))
    return 2 * half * total


# Alternative finite formula from the geometric identity in the note.
N = 52
weights = [(-1) ** j * sum(comb(N, k) for k in range(j + 1, N + 1)) for j in range(N)]


def finite(d, L):
    # Keep N geometric terms in 1/(1+exp(-|v|)). This yields a lower bound.
    r = L / d
    total = A(0)
    for j, c in enumerate(weights):
        h = A(2 * j + 1) / 2
        for sign in (-1, 1):
            total += (
                c
                * (h * (d * d * h / 2 + sign * L)).exp()
                * ((h * d + sign * r) / A(2).sqrt()).erfc()
            )
    return d * d * (L / 2 - d * d / 8).exp() * total / 2 ** (N + 1)


if alternate:
    f = finite
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent / "current" / "checks"))
    from Appendix_E_guarantee import heat_center, gaussian_moments

    mu = gaussian_moments(32)

    def f(d, L):
        return d * (L / 2 - d * d / 8).exp() * heat_center(d, L, 0, mu, 15)[0]


# Affine minorants in action displacement. Only log-odds and d enter here.
alphas = [A(i) / 200 for i in range(76, 7, -1)]
knots = [
    A(i) / 100
    for i in list(range(380, 800, 20))
    + list(range(800, 870, 5))
    + list(range(870, 1100, 1))
    + list(range(1100, 1201, 10))
]


def support_at(L, nu, R):
    assert R * 12 / 2 < L
    prices = [f(d, L).lower() for d in knots]
    assert min(prices) > 0
    low = [12 * k for k in alphas]
    for lo, hi, v0, v1 in zip(knots, knots[1:], prices, prices[1:]):
        D = lo.union(hi)
        eps = (nu * (nu / 2).exp() / D) * (
            R / 2 + ((R * (D / 2 + L / D)).exp() - A(".96")) / R
        )
        assert eps < 1
        factor = (1 - eps.upper()) ** 2
        center = (v0 * v1).sqrt() * factor
        change = (v1 / v0).log() / 2
        for z, y in ((lo, center * (1 - change)), (hi, center * (1 + change))):
            low = [
                min(old.lower(), (y + z * alpha).lower())
                for old, alpha in zip(low, alphas)
            ]
    assert f(A("3.8"), L) * (LIM - R) ** 2 / A("3.8") ** 2 > A("1.16")
    return low


# Quantities on the measured fifth and sixth panels, in outward coordinates.
l, h = nums(".0241 .325")
l5, h5 = nums(".0313 .34")
r = A(".000000263")
vv = A(".00048")
assert A(".03854") * 25 / A("40.3597") < l
assert A(".03854") * (t - A("40.3597")) < h
assert A(".03866") * 25 / A("31.966") < l5
assert A(".03866") * (A("40.385") - A("31.966")) < h5
assert A(".367") * r < A("1e-7")
assert A(".000531") * (1 + r) < A(".000532")
assert A("44.5947") - A("1e-7") > A("44.594699")
assert l5**2 / 2 < A(".0005") and (l + h) / 2 < A(".2")


def drift(z):
    J = ((h * z).exp() - 1) / h
    s = A("5.5")
    later = 1 + l + (1 + l + s) * phi(A(0)) * (((s * z).exp() - 1) / z if z != 0 else s)
    return (V / 2).exp() * (V * J + l * (1 + V * (J - z) / h) + r * later) - l * (
        1 - Q(s - z)
    )


def near_coeff(w, lo):
    D = w - v0

    def c(y):
        return lo - v1 - J(D + y, l5, h5, vv) - (A(".2") - y) * V

    assert A("8") < c(A(-7)) < 9 and A("8") < c(A("-1.8")) < 9
    assert A("1.69") < lo - v1 - 7 and D < A("8.73")

    # Posterior weight of the fifth group after omitting earlier actions.
    def p(y):
        a = y + lo - v1
        lower = 1 + A(".00046") * (
            (1 - (A(".0313") * a + A(".0005")) / 3) * (a - A(".17")) ** 2 / 2 - A(".5")
        )
        return lower / (
            lower
            + (1 + r + V * y * y * (-l * y).exp() / 2) * (D * (y + D / 2) - L).exp()
        )

    z0 = A(".24")

    def integ(i, power):
        def kernel(y, _):
            u = c(y) * p(y)
            return phi(y - z0) * (y - z0 if i else 1) * u**power

        if alternate:
            return integrate(lambda y: kernel(y, None), A(-7), A("-1.8"), 208)
        return acb.integral(kernel, -7, A("-1.8")).real

    C1, B1 = integ(0, 1), integ(1, 1)
    C2, B2 = integ(0, 2), integ(1, 2)
    I = (C2 - z0 * B2 - A(".000005")).lower()
    K = (-B2 - 2 * (C1 - z0 * B1) + 2 * j0).upper()
    J2 = (1 + 2 * B1 - 2 * (j1 - j0) / A(".65")).lower()
    assert K > A(".006")
    assert (1 - J2) * A(".65") ** 2 + (K - A(".006")) * A(".65") > I + A(
        ".000072"
    ) and J2 < 1
    assert 0 < K and A(".9") < J2 and 2 * J2 * (t - w) > K
    return I, K, J2


def terms(s):
    # Retain a sixth-mean penalty once per wing. The centered penalty
    # remains available for the next conditional variance bound.
    lo, w = s
    I, K, J2 = near_coeff(w, lo)
    excess = max(A(0), (lo - A("44.608655")).lower(), (A("44.608653") - w).lower())
    gain = A(".00025") * (q(R1) - q(t)) * excess**2

    def cost(l, ml):
        n, x, y = ml
        return (
            (a * J2 * (y - 2 * w * x + w * w * n) - a * K * (x - w * n)) / (a + J2)
            + n * (I - K * K / (4 * (J2 + a)))
            + gain
        )

    def est(x):
        h = x - w
        return a * h * h + I - (2 * a * h + K) ** 2 / (4 * (J2 + a))

    return (lo, w, cost, est)


def solve(round_number):
    global v0, v1, R0, R1, T1, L, V, j0, j1
    if round_number == 1:
        row = "35.89966 35.89985 40.3685 40.3748 31.972106 .000532"
    else:
        row = "35.899749 35.899757 40.37154 40.37179 31.9720972 .00035"
    v0, v1, R0, R1, T1, V = nums(row)
    m = q(R1) - q(t)
    L = ((q(T1) - q(R0)) / (q(R0) - q(t))).log().lower()
    assert q(t) / m < r
    print("Pass", round_number, "log mass ratio at least", L.str(12), flush=True)
    j0, j1 = drift(A(0)), drift(A(".65"))
    assert drift(A("1.5")) < A(".003")
    assert A("1.5") ** 2 * Q(A(4)) < A(".000072")
    assert 2 * (V * (V / 2).exp() * l / 2 + r * (V / 2).exp()) * 9 * Q(A("1.8")) + A(
        ".65"
    ) ** 2 * Q(A("4.85")) < A(".000005")
    k = 26
    dL = A(".05") if round_number == 1 else A(".025")
    logs = [A("11.8") + i * dL for i in range(119 if round_number == 1 else 237)]
    ratio = [z.exp() for z in logs]
    prices = [support_at(z - V / 2, V, A(".325")) for z in logs]
    end = u + A(k) / 25
    assert len(alphas) == 69
    edges = [u + A(i) / 25 for i in range(141)]

    def weight(x):
        return max(A(".06"), 1 - A(".21") * (x - A("49.44")))

    def lines(left, right):
        midpoint = (left + right) / 2
        # A suggestion only. Every selected line is checked before use.
        j0 = int(float((A(".36") - A(".07") * (midpoint - A("49.44"))) * 200))
        js = [j for j in range(69) if abs(76 - j - j0) <= 4]
        if not js:
            js = [0 if j0 > 76 else 68]
        N, X, _ = moments(left, right)
        assert weight(midpoint) > 0
        return (left, right, N, X, weight(midpoint), js)

    cached = [lines(x, y) for x, y in zip(edges, edges[1:])]

    def ev(data, Z, final=False, bridge=False):
        # Concavity in m*k, not in the log. The bridge needs a pointwise
        # bound at its right endpoint, other cells use integrated lines.
        x, y, n, f, w, js = data
        r = w * m / Z
        j = bisect_right(ratio, r) - 1
        assert 0 <= j < len(ratio) - 1 and ratio[j] <= r <= ratio[j + 1]
        rho = (r - ratio[j]) / (ratio[j + 1] - ratio[j])
        c0 = prices[j]
        c1 = prices[j + 1]
        best = A(0)
        for idx in js:
            alpha = alphas[idx]
            v = (
                c0[idx]
                + rho * (c1[idx] - c0[idx])
                - alpha * alpha / (4 * a)
                + alpha * b
            )
            if not v - alpha * x < A("1.16"):
                continue
            if final and not v - alpha * x < A("1.02"):
                continue
            val = (v - alpha * y if bridge else v * n - alpha * f).lower()
            if val > best:
                best = val
        return best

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
    intervals = [terms(pair) for pair in zip(cuts, cuts[1:])]
    results = []

    def add(left, delta, far, p):
        ml = moments(t, left)
        for j, (lo, w, cost, est) in enumerate(intervals):
            value = (
                cost(left, ml)
                + delta * min(est(left).lower(), p)
                + far
                - A(".38") * q(left) * max(A(0), (b - lo).upper())
            )
            results.append(((2 * value).lower(), j, left))

    assert all(est(end) > A("1.02") for _, _, _, est in intervals)
    N = 25 if round_number == 1 else 100
    for i in range(k + 1):
        final = i == k
        cells = cached[i + 1 :]
        after = sum(z[4] * z[2] for z in cells)
        for p in range(1) if final else range(N):
            left = edges[i] + A(p) / (25 * N)
            right = left if final else edges[i] + A(p + 1) / (25 * N)
            first = lines(right, edges[i + 1])
            Z = after + first[4] * (q(left) - q(edges[i + 1]))
            assert Z > 0
            price = ev((left, right, None, None, first[4], first[5]), Z, bridge=True)
            far = ev(first, Z, final) + sum(ev(cell, Z, final) for cell in cells)
            add(left, q(left) - q(right), far, price)
    assert len(intervals) == 33 and len(results) == 33 * (k * N + 1)
    value, j, where = min(results)

    print("Two-wing contribution including sixth means", value.str(19))
    print(
        "Weakest lower estimate on cell beginning at",
        where.str(10),
        "mean interval",
        j + 1,
        "of",
        len(intervals),
    )
    print("Conditional lower endpoint", (retained + value).str(46))
    print("Conditional gap", (ceiling - retained - value).str(16), flush=True)
    if round_number == 1:
        assert value > A("1.42319569e-22")
        assert ceiling - retained - value < A("2e-25")
    else:
        assert value > A("1.42366393e-22")
        assert retained + value > floor


if __name__ == "__main__":
    print("Finite tails and Taylor" if alternate else "Heat and Arb integration")
    solve(1)
    solve(2)
    print("PASS given the retained comparison, group bounds and estimator identities")
    print("0.166922310095540647682618176 < J* < 0.166922310095540647682618268095951")
    print("Gap < 9.21e-26")
