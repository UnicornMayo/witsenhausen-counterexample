#!/usr/bin/env python3
"""Appendix E. The remaining comparison for a pair of neighboring groups.

Python 3.12 with python-flint 0.9.0 and assertions enabled. No input files.
All scalar functions use the exact Gaussian integrals. The sign test operates
on the entire parameter range of each of the stated analytic formulas.
"""

from contextlib import contextmanager
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction

import flint
from flint import arb as A, arb_poly as P, arb_mat as M, ctx


# Polynomial arithmetic on Chebyshev modes T_i(Y) T_j(X).
NX, NY = 23, 21


@contextmanager
def interval(degree):
    global NX, NY
    old = NX, NY
    NX, NY = degree, 0
    try:
        yield
    finally:
        NX, NY = old


def cosines(n):
    return [
        [(A.pi() * i * (2 * j + 1) / (2 * n)).cos() for j in range(n)] for i in range(n)
    ]


def norm(seq):
    return sum(map(abs, seq), A(0)).upper()


def co(a):
    return a if isinstance(a, A) else A(str(a))


@lru_cache(None)
def mats(n):
    g = M(cosines(n))
    h = M(g)
    for i in range(n):
        for j in range(n):
            h[i, j] = g[i, j] * ((2 if i else 1) / A(n))
    return g, h


class C:
    """A polynomial in two real Chebyshev variables and an absolute error bound."""

    def __init__(self, v=0, err=0):
        if isinstance(v, C):
            self.p = v.p
            self.r = (v.r + err).upper()
        elif isinstance(v, M):
            self.p = v
            self.r = A(err).upper()
        else:
            self.p = M(NY + 1, NX + 1)
            self.p[0, 0] = co(v)
            self.r = A(err).upper()

    def plus(self, x):
        if isinstance(x, C):
            return C(self.p + x.p, self.r + x.r)
        b = M(self.p)
        b[0, 0] += co(x)
        return C(b, self.r)

    __add__ = plus
    __radd__ = plus

    def __sub__(self, x):
        return self + (-x)

    def __neg__(self):
        return C(-self.p, self.r)

    def __rsub__(self, x):
        return -self + x

    @property
    def c(self):
        return self.p[0, 0]

    def norm(self):
        return (self.n0() + self.r).upper()

    @lru_cache(40)
    def n0(self):
        return norm(self.p.entries())

    def span(self):
        return self.c + A(0, self.r + norm(self.p.entries()[1:]))

    @lru_cache(40)
    def poly(self):
        rows = []
        z = [A(0)] * (2 * NX)
        for v in self.p.tolist():
            rows.append(v[:0:-1] + [2 * v[0]] + v[1:] + z)
        rows[0] = [a * 2 for a in rows[0]]
        return P(sum(rows[:0:-1] + rows, []))

    def mul(self, b):
        if not isinstance(b, C):
            return C(self.p * co(b), self.r * abs(co(b)))
        q = self.poly() * b.poly()
        # product is symmetric in X,Y; only keep nonnegative modes.
        u = M(NY + 1, NX + 1)
        err = self.r * b.norm() + b.r * self.n0()
        for i in range(2 * NY + 1):
            off = (4 * NX + 1) * (2 * NY + i) + 2 * NX
            for j in range(2 * NX + 1):
                v = q[off + j] / ((4 if i == 0 else 2) * (4 if j == 0 else 2))
                if i <= NY and j <= NX:
                    u[i, j] = v
                else:
                    err += abs(v)
        return C(u, err)

    __mul__ = mul
    __rmul__ = mul

    def __truediv__(self, b):
        return self * b.inv() if isinstance(b, C) else self * (1 / co(b))

    def __rtruediv__(self, b):
        return self.inv() * b

    def __pow__(self, n):
        if n == 0:
            return C(1)
        if n == 1:
            return self
        if n < 0:
            return self.inv() ** (-n)
        a = self ** (n // 2)
        return a * a * (self if n % 2 else 1)

    # The discrete cosine transform proposes a witness. Every use checks a residual.
    def fit(self, f):
        q, r = mats(NY + 1)
        x, y = mats(NX + 1)
        v = q.transpose() * self.p * x
        m = M([[f(x).mid() for x in row] for row in v.tolist()])
        return C(r * m * y.transpose())

    def inv(self):
        q = self.fit(lambda x: 1 / x)
        r = (1 - self * q).norm()
        assert r < 1, (r, self.span(), self.r)
        return C(q, r * q.n0() / (1 - r))

    def sqrt(self):
        q = self.fit(lambda x: x.sqrt())
        m = q.span().lower()
        if not m > 0:
            m = 1 / q.inv().norm()
            assert q.c > 0
        r = (self - q * q).norm()
        assert r < m * m, (r, m)
        return C(q, r / (m + (m * m - r).sqrt()))

    def exp(self):
        v = self - self.c.mid()
        k = v.norm()
        x = 1
        n = 20
        while k > x:
            x *= 2
        v = v / x
        k = k / x
        # Taylor polynomial of degree 20 evaluated in blocks of five
        co = [1 / A(factorial(j)) for j in range(n + 1)]
        p = [C(1), v, v**2, v**3, v**4]
        w = p[-1] * v
        f = C(co[-1])
        for j in range(15, -1, -5):
            f = f * w + sum(p[i] * co[j + i] for i in range(5))
        f = C(f, 3 * k**21 / A(factorial(21)))
        return (f**x) * self.c.mid().exp()

    def log(self):
        q = self.fit(lambda x: x.log())
        r = (1 - self * (-q).exp()).norm()
        assert r < 1, (r, self.span(), self.r)
        return C(q, r / (1 - r))

    def slack(self):
        q = self.fit(lambda x: 1 / x)
        return (1 - q * self).norm()

    # Nonvanishing on a connected set and a positive mean give a uniform sign.
    def positive(self, title):
        x = self.span().lower()
        if x > 0:
            return x
        e = self.slack()
        assert self.c > 0 and e < 1, (title, e, self.c, self.r)
        return (1 - e) / self.fit(lambda x: 1 / x).n0()

    def __str__(self):
        return (
            "("
            + self.c.str(7)
            + " +/- "
            + norm(self.p.entries()[1:]).str(4)
            + " e="
            + self.r.str(4)
            + ")"
        )


def axes():
    x = M(NY + 1, NX + 1)
    y = M(NY + 1, NX + 1)
    x[0, 1] = 1
    if NY:
        y[1, 0] = 1
    return C(x), C(y)


# Gaussian kernel derivatives from a single subtracted exponential.
def gaussian_moments(n):
    """Absolute moments through order n of a standard normal."""
    m = [A(1), (2 / A.pi()).sqrt()]
    for i in range(2, n + 1):
        m.append((i - 1) * m[i - 2])
    return m


def heat_center(D, L, m, mu, depth=9):
    """D^(j+1) (-partial_L)^j E K(D Z - L) for j = 0,...,m."""
    # Taylor coefficients of pi sec(pi t) - 1/(1/4 - t^2).
    pi = A.pi()
    sec = [pi]
    for i in range(1, depth):
        sec.append(
            -sum(
                (-1) ** j * pi ** (2 * j) * sec[i - j] / factorial(2 * j)
                for j in range(1, i + 1)
            )
        )
    b = [x - 4 ** (i + 1) for i, x in enumerate(sec)]
    x = L / D
    M = 2 * depth
    H = [A(1), x]
    for j in range(2, m + M):
        H.append(x * H[-1] - (j - 1) * H[-2])
    phi0 = (2 * pi).rsqrt()
    phi = phi0 * (-x * x / 2).exp()
    err = 2 * phi0 * (A(2) / 3) ** (M + 1) / D**M
    a = [
        phi * sum(u * H[2 * i + j] / D ** (2 * i) for i, u in enumerate(b))
        + A(0, err * mu[M + j])
        for j in range(m + 1)
    ]
    for sign in (-1, 1):
        v = (
            D
            * (D * D / 8 + sign * L / 2).exp()
            * ((D / 2 + sign * x) / A(2).sqrt()).erfc()
            / 2
        )
        for j in range(m + 1):
            a[j] += v
            v = sign * D * (phi * H[j] - v / 2)
    return a


def heat(d, L, j=6, n=76):
    """Return derivatives in the log mass ratio via the heat equation."""
    D = d.c.mid()
    assert D > 0
    ell = L.c.mid()
    a = (ell - L) / D
    b = (d / D) ** 2 - 1
    assert b.norm() < 1
    mu = gaussian_moments(n + j + 30)
    h = heat_center(D, ell, n + j - 1, mu, 15)
    p = C(1)
    t = a
    v = [p * h[k] + a * h[k + 1] for k in range(j)]
    for i in range(2, n + 1):
        p, t = t, (a * t + b * p) / i
        v = [x + t * h[k + i] for k, x in enumerate(v)]
    for k in range(j):
        u = a.norm() * A(n + 1 + k).sqrt() / (n + 1)
        w = b.norm() * max(n + 1, n + k) / (n + 1)
        assert u + w < 1
        r = (
            (A.pi() / 2).sqrt()
            * ((u + w) * t.norm() * mu[n + k] + w * p.norm() * mu[n - 1 + k])
            / (1 - u - w)
        )
        v[k] = C(v[k], r) / D ** (k + 1)
    return v


# Gaussian integrals in units of the density at the first argument.
def ratio(a, b):
    return ((b - a) * (b + a) / 50).exp()


def moments(z, w, d0, j=4, n=70):
    # integral on [w,w+d0] normalized to gamma(z), in powers of x-z
    D = w - z
    a = -w * d0 / 25
    b = -d0 * d0 / 25
    t, p = C(1), C(0)
    out = [C(1) / i for i in range(1, j + 2)]
    for i in range(1, n):
        p, t = t, (a * t + b * p) / i
        out = [v + t / (i + q + 1) for q, v in enumerate(out)]
    A0 = a.norm()
    B0 = b.norm()
    assert A0 + B0 < n
    err = ((A0 + B0) * t.norm() + B0 * p.norm()) / (n - A0 - B0)
    v = ratio(w, z)
    return shift(
        [C(m, err / (n + i + 1)) * v * d0 ** (i + 1) for i, m in enumerate(out)], -D, 1
    )


def shift(M, h, k):
    return [
        sum(comb(i, j) * M[j] * (-h) ** (i - j) for j in range(i + 1)) * k**i
        for i in range(len(M))
    ]


def dot(q, v):
    return sum(x * y for x, y in zip(q, v))


def at(q, x):
    y = C(0)
    for v in reversed(q):
        y = y * x + v
    return y


def R(x):
    return (1 + ((x + A("6.8")) / A("21.2")) ** 2).sqrt() + A("2.244")


def N(x):
    a = x + R(x) + A("2.244") - A("6.8")
    k = 1 - 1 / A("21.2") ** 2
    return (a + (k + (a / A("21.2")) ** 2).sqrt()) / k + A("6.8")


def inputs(d, L):
    w = heat(d, L)

    def edge(sign):
        q = [
            sum(comb(i, j) * w[j] * sign**j / 2 ** (i - j) for j in range(i + 1))
            for i in range(6)
        ]
        u = (-sign * L / 2 - d**2 / 8).exp()
        v = [
            u * d**i / factorial(i) * (d**2 * (q[i] - q[i + 1]) - 2 * i * q[i - 1])
            for i in (0, 2, 3)
        ]
        v += [
            u * d**i / factorial(i) * (-(d**2) * (q[i + 1] - q[i + 2]) + 2 * i * q[i])
            for i in (2, 3)
        ]
        t = (-sign * L).exp()
        div = 800
        return v + [(1 + t) / div, -t / div]

    return edge(1), edge(-1)


def plus(a, b, sign=1):
    return [x + y * sign for x, y in zip(a, b)]


def conv(a, b):
    t = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i + j] += x * y
    return t


def vec(u, a, e, chi, b, q, g=0):
    c = [-3 * b * u, 2 * chi, 3 * b]
    return plus([a + e * u * u, -3 * b * u, chi, b, -2 * g], conv(c, c), -q)


def reference(x):
    """Offset, predictor, overlap coefficients and outward potential."""
    Z = [-N(-x), x]
    for i in range(3):
        Z.append(N(Z[-1]))
    M0 = []
    for z in Z:
        M0.append(plus(moments(z, z, R(z)), moments(z, z, -R(-z)), -1))
    edges = []
    for i in range(4):
        u, v = Z[i : i + 2]
        L = M0[i][0].log() - M0[i + 1][0].log() + (v**2 - u**2) / 50
        edges.append(inputs(v - u, L))
    vplus = 0
    for i in (1, 2, 3, 4):
        z = Z[i]
        m = M0[i]
        h = m[1] / m[0]
        a0, alpha0, beta0 = edges[i - 1][1][:3]
        if i == 4:
            lam = A(".0016") / (A("1.04") + alpha0)
            val = (a0 - A(".16691")) * m[0] + A(".04") * m[2] - lam * (m[2] - m[1] * h)
        else:
            a, alpha, beta = edges[i][0][:3]
            D = A("1.04") + alpha + alpha0
            k = A(".04") / D
            u = (m[2] / m[0] - h**2) * k * k
            if i == 1:
                outputs = [h, k, u, a, alpha, beta, a0, alpha0, beta0]
                continue
            terms = plus(
                vec(u, a, A(".82"), -A("1.64") * u, beta, 1),
                vec(u, a0, A(".82"), -A("1.64") * u, -beta0, 1),
            )
            terms[2] -= D
            val = dot(shift(m, h, k), terms) + A(".04") * m[2] - A(".16691") * m[0]
        vplus -= val * ratio(z, x + R(x))
    return outputs + [vplus]


def lift(z):
    """Evaluate the reference once in its one scalar argument."""
    mid = z.c.mid()
    eps = (z - mid).norm()
    with interval(32):
        X, _ = axes()
        fields = reference(mid + eps * X)
    w = (z - mid) / eps
    b = [C(1), w]
    for i in range(2, 33):
        b.append(2 * w * b[-1] - b[-2])
    return [C(dot(f.p.entries(), b), f.r) for f in fields]


def state(z, p, q):
    a = -R(-z)
    b = R(z)
    left = moments(z, z, a)
    right = moments(z, z, b)
    strip = moments(z, z + b, q - b)
    end = moments(z, z + a, p - a, 1)
    actual = moments(z, z, p)
    ref = [x - y for x, y in zip(right, left)]
    # Center the moments before combining interval endpoints.
    # E = integral[p,q] = integral[0,q] - integral[0,p]
    mass = [r - v for r, v in zip(moments(z, z, q), actual)]
    return ref, strip, end, mass


def incidence(z, p, q, meta, actual, B, eta, flip):
    """Oriented price, two endpoint slopes and mass derivative of the correction."""
    h, k, u, v, alpha, beta, w, alpha0, beta0, v0 = meta
    if flip:
        h, v, alpha, beta, w, alpha0, beta0 = -h, w, alpha0, beta0, v, alpha, beta
    p0 = vec(u, v, A(".82"), -A("1.64") * u, beta, 1)
    m0 = vec(u, w, A(".82"), -A("1.64") * u, -beta0, 1)
    base = plus(p0, m0)
    base[2] -= A("1.04") + alpha + alpha0
    a, p1, b, dp, db, g, dg = B
    t = p1 - alpha - 2 * eta * u
    delta = plus(vec(u, a, eta, t, b, A(".625"), g), p0, -1)
    deriv = plus(
        [0, -3 * db * u, dp, db, -2 * dg],
        conv([-3 * b * u, 2 * t, 3 * b], [-3 * db * u, 2 * dp, 3 * db]),
        -A("1.25"),
    )
    ref, strip, end, m = actual
    W = shift(m, h, k)

    def cost(mu):
        return dot(shift(mu, h, k), base) + A(".04") * mu[2] - A(".16691") * mu[0]

    price = cost(ref) - v0 * ratio(z - R(-z), z) if flip else v0 * ratio(z + R(z), z)
    price += (
        cost(strip)
        - A(".085") * (strip[1] - R(z) * strip[0])
        + A(".08") * (end[1] + R(-z) * end[0])
        + dot(W, delta)
    )
    gp = A(".08") * (p + R(-z)) - at(delta, k * (p - h))
    gq = (
        A(".04") * q * q
        - A(".16691")
        - A(".085") * (q - R(z))
        + at(plus(base, delta), k * (q - h))
    )
    return price, gp, gq, dot(deriv, W)


# Reference triples and the two endpoint rates.
def comparison(lo, hi):
    """Exact costs and their gradients at a reference triple, in the two orientations."""
    X, Y = axes()
    z = (co(lo) + co(hi)) / 2 + (co(hi) - co(lo)) * X / 2
    low = A("5.8") if hi == 0 else A("5.8") + A(".6") * z * (z - 10) / 119
    rad = (A("8.26") - low) / 2
    dc = A("8.26") - rad
    d = dc + rad * Y
    y = z + d
    mid = z + d / 2
    e = d - R(z) - R(-y)
    p = -R(-z)
    s = -R(y)
    q = R(z) + e / 2
    left = lift(-z if hi <= 0 else z)
    v = lift(y)

    def evaluate(q):
        m1 = state(z, p, q)
        m2 = state(-y, s, d - q)
        m = m1[-1][0]
        n = m2[-1][0]
        L = m.log() - n.log() + d * mid / 25
        f, b = inputs(d, L)
        eta = A(".74") + A(".05") * (d - A("6.59")) ** 2
        f1, g1, g2, l1 = incidence(z, p, q, left, m1, f, eta, hi <= 0)
        f2, g3, g4, l2 = incidence(-y, s, d - q, v, m2, b, eta, True)
        c = ratio(z, mid)
        r = ratio(y, mid)
        cost = c * f1 + r * f2
        t = l1 * c - l2 * r
        c1 = t / (m * c)
        c2 = t / (n * r)
        g1 -= c1
        g3 = -g3 - c2
        g2 += -g4 + c1 + c2
        return cost, g1, g2, g3

    slope = evaluate(q)[2]
    # A polynomial witness is enough at the first step. All costs and slopes
    # at the updated reference are subsequently enclosed, with full errors.
    slope = C(M([[v.mid() for v in row] for row in slope.p.tolist()]))
    origin = q
    lam = A(".04")
    t = (N(z) - z - dc) / rad
    # A final group that follows z <= 0 costs enough in spacing alone.
    rates = (0,) if hi == 0 else (0, A(".014"))
    for rate in rates:
        q = origin - A("2.25") * (slope - rate)
        cost, g1, g2, g3 = evaluate(q)
        q0 = z + q
        p0 = z + p
        s0 = y + A("2.16")
        Aterm = moments(mid, q0, d - A("3.18") - q, 0)[0]
        for w, ell, r in [
            (-p, "1.9", "4.4"),
            (-s, "2.16", "4.81"),
            (q, "1.9", "4.81"),
            (d - q, "1.9", "4.81"),
            (q - d / 2, "-.6", ".6"),
            (z + q, "-.96", "21.81"),
        ]:
            (w - A(ell)).positive("switch lower")
            (A(r) - w).positive("switch upper")

        # The bound on the density integral retains the sign of x*g.
        def debit(x, g, k):
            h = k - x * g / 75
            h.positive("positive denominator")
            return ratio(x, mid) * g * g / (2 * h)

        cost -= debit(p0, g1, A(".015")) + ratio(s0, mid) * g3 * g3 / A(".03")
        h = cost + rate * Aterm - debit(q0, g2 - rate, lam)
        certify(h, t, bool(rate), rad, z)
        extra(h, t, bool(rate), rad, z)


def divide(rows, t):
    """Divide a Chebyshev polynomial in Y by Y-t(X)."""
    n = len(rows) - 1
    b = [C(0) for _ in range(n + 2)]
    for i in range(n, 1, -1):
        b[i - 1] = 2 * rows[i] + 2 * t * b[i] - b[i + 1]
    b[0] = rows[1] + t * b[1] - b[2] / 2
    return rows[0] + t * b[0] - b[1] / 2, b[:n]


def certify(h, t, charged, rad, z):
    """Bound the cubic remainder in spacing, then test functions of X only."""
    err = (h.r + sum(v.rad() for v in h.p.entries())).upper()
    with interval(NX):

        def univariate(f):
            return C(M([f.p.tolist()[0]]), f.r) if isinstance(f, C) else C(f)

        root = univariate(t)
        width = univariate(rad)
        v = univariate(z) / 17
        rows = [C(M([[v.mid() for v in row]])) for row in h.p.tolist()]
        a, rows = divide(rows, root)
        b, rows = divide(rows, root)
        c, q = divide(rows, root)
        a -= err + A("15e-6") * (1 - v**4)
        c -= (A(".068") + A(".026") * (1 - v**2) ** 3) * width**2
        base = a.positive("contact")
        # Keep the first three nonconstant modes pointwise in X.
        alt = [(-1) ** j * q[j] for j in (1, 2, 3)]
        for p in alt:
            p.positive("alternating coefficient")
        spread = sum(alt) + sum(p.norm() for p in q[4:])
        for sign in (-1, 1):
            length = 1 - sign * root
            length.positive("length")
            u = a + sign * b * length
            v2 = u + c * length**2
            disc = (4 * a * v2 - u * u).positive("quadratic discriminant")
            end = (v2 + length**3 * (sign * q[0] - spread)).positive("cubic endpoint")
            print(
                "terminal" if charged else "zero",
                sign,
                "contact",
                base.str(5),
                "discriminant",
                disc.str(5),
                "endpoint",
                end.str(5),
                flush=True,
            )


"""Insert these functions before verify() and call terminal() at 224 bits."""


def late_height(r):
    t = r - A("3.75")
    return A("7.783") + t * (A(".23") - A(".01") * t)


def stop_int(q, width):
    """Integrals of (q+width-x)^j on [q,q+width], normalized by gamma(q)."""
    m = moments(q, q, width, 2)
    return m[0], width * m[0] - m[1], width**2 * m[0] - 2 * width * m[1] + m[2]


def terminal_cell(lo, hi, late, margin):
    x, _ = axes()
    z = (A(lo) + A(hi)) / 2 + (A(hi) - A(lo)) * x / 2
    r = R(z)
    q = z + r
    g = (-q * q / 50).exp() / (5 * (2 * A.pi()).sqrt())
    c = q.c.mid()
    # Tail at fixed c, then subtract the signed interval [c,q].
    n = (A.pi() * A("12.5")).sqrt() * (c / A(50).sqrt()).erfc() * (q * q / 50).exp()
    n -= moments(q, c, q - c, 0)[0]
    h, k, u, a, alpha, beta, ai, alphai, betai, v = reference(z)
    for p in (a, alpha, beta, betai, A(".019") - alpha, A(".18") - betai):
        p.positive("nominal bound")
    nominal = vec(u, a, A(".82"), -A("1.64") * u, beta, 1)
    incoming = vec(u, ai, A(".82"), -A("1.64") * u, -betai, 1)
    absent = vec(u, 0, A(".5"), -alpha - u, 0, 1)
    delta = plus(absent, nominal, -1)
    ref = plus(moments(z, z, r), moments(z, z, -R(-z)), -1)
    e = A(".153")
    cap = (
        a + A(".32") * u**2
        + ((1 + 4 * alpha + 8 * u) * alpha + (A(".64") + 4 * u) * u) * e**2
        + beta * (e**3 + 3 * u * e) + (3 * beta * (e**2 + u) + A("3.28") * u * e)**2
    )
    eps = ratio(z - A("4.81"), q) * cap**2 / A(".16")
    U = v + dot(shift(ref, h, k), delta) * ratio(z, q) - eps - A(".16691") * n
    t = k * (r - h)
    j = A(".04") * r**2 - A(".04") * (r - h) * t + at(plus(absent, incoming), t)
    if late:
        H = late_height(r)
        top = stop_int(q, H - r)
        bot = stop_int(q, H - A("2.625") - r)
        I = A(".04") * (top[2] - bot[2])
        j -= A(".21") * (H - A("1.3125") - r)
        j += A(".08") * (A(".23") - A(".02") * (r - A("3.75"))) * (top[1] - bot[1])
    else:
        b = A(".277") + A(".0008") * z
        H = A("5.145") + A(".052") * z + b * r
        w = A("7.93") - H
        V = (A("7.93") + H) / 2 - A("2.125") / w
        m = stop_int(q, V - r)
        I = A(".04") * stop_int(q, A("7.93") - r)[2] - A(".08") * w * m[1] - A(".000036") * n
        j += A(".000036") - A(".17") - A(".04") * (H - r)**2
        j += A(".08") * b * ((H - V) * m[0] + m[1])
    lam = A(".24" if late else ".20")
    (r - j / lam - A("3.2" if late else "3.1")).positive("prediction lower")
    (A("4.2") - r + j / lam).positive("prediction upper")
    den = lam - q * j / 75
    den.positive("signed debit")
    surplus = A(".78") + (U + I - j**2 / (2 * den)) * g * 10**6
    lower = surplus.positive("terminal surplus")
    assert lower > A(margin)
    print("Terminal", lo, hi, "surplus over -.78 in millionths", lower.str(8), flush=True)


def terminal():
    with interval(32):
        x, _ = axes()
        r = A("3.485") + A("1.325") * x
        q = 17 + r
        H = late_height(r)
        W = A(".08") * (stop_int(q, H - r)[1] - stop_int(q, H - A("2.625") - r)[1])
        m = -moments(q, q, -A("3.18") - r, 0)[0]
        L = A("4.90") + (H - A("7.70")) / A(".27")
        (A(".21") * m - W * (L + A(".0055")).exp()).positive("terminal mass")
    with interval(14):
        for lo, hi, early, margin in [
            ("7.3", "11", True, "7.14"),
            ("11", "14", True, "1.24"),
            ("14", "17", True, ".3434"),
            ("17", "18", False, ".0171"),
            ("18", "21", False, ".3634"),
            ("21", "26", False, ".738"),
        ]:
            terminal_cell(lo, hi, not early, margin)


def five_edges():
    """Residual beyond the 0.068 spacing coefficient, in units of 10^-6.

    Requires terminal gains over -0.78 of 1.2 before 14, 0.34 outside
    [17,18), and 0.017 everywhere. Keep the separate terminal tests.
    """
    def density(x):
        return (-x*x/50).exp() / (50*A.pi()).sqrt()

    def F(z):
        return 15*(1-(z/17)**4)*density((z+N(z))/2)

    def H(b):
        return F(-b)+F(b)+F(N(-b))+F(N(b))+F(N(N(-b)))

    def coefficient(z, m):
        return 26000*(1-(A(z)/17)**2)**3*density(A(m))

    def slope(z, m):
        x = A(m)
        return 15*density(x)*(4*A(z)**3/17**4 + A("1.05")*x/25)

    assert N(A("-3.75")) > A("2.71") and N(A(0)) < A("6.59")
    assert N(A(0)) > A("6.40") and N(A("3.75")) < A("10.45")
    assert N(A("2.71")) > A("9.11") and N(A("6.59")) < A("13.59")
    assert 15*density(A("10.50")) < A(".132") < A("1.2") - A(".34")
    assert 12000*density(A("3.30")) > 700
    assert 12000*density(A("7.10")) > 320
    assert coefficient("6.59","10.09") > 160
    assert coefficient("10.45","14.58") > 7
    assert coefficient("13.59","17.72") > A(".18")
    assert 15*density(A(5))/10 < A(".073")
    assert 15*density(A("12.31"))*A("12.31")/50 < A(".015")
    # The derivative of the density decreases in magnitude beyond five.
    assert slope("10.45", "5.91") < A(".19")
    assert slope("13.59", "12.31") < A(".04")
    assert A(".073")+A(".19")+A("1.10")*A(".04") < A(".31")
    assert A(".073")+A(".04") < A(".12")
    w = list(map(A, (700, 320, 160, 7, ".18")))
    a = list(map(A, (".31", ".31", ".12", ".073", ".015")))
    assert sum(x*x/(A(".8")*y) for x,y in zip(a,w)) < A(".004")
    assert A(".99")+A("1.65")*A("3.75") < 10000*A(".03")**2
    assert A("1.65")*density(A("3.295")) > A("4.48")*density(A(5))/5
    assert A(".99")*density(A("3.295"))+A("4.48")*density(A("3.35")) > A(".349")

    # Taylor coefficients at each center and the interval coefficient of order 7.
    old = ctx.cap
    try:
        ctx.cap = 8
        h = A(15)/16
        for c, limit in [(h,"2.2660006"), (3*h,"2.2665265")]:
            f = H(flint.arb_series([c,1]))
            g = H(flint.arb_series([(c-h).union(c+h),1]))
            lower = f[0]-sum(abs(f[j])*h**j for j in range(1,7))-abs(g[7])*h**7
            print("Five pairs, reference lower bound", lower.lower().str(13))
            assert lower > A(limit) > A("2.266")
    finally:
        ctx.cap = old

    assert N(N(A("3.25"))) < A("16.74")
    assert N(N(N(A("-3.25")))) < A("16.74")
    assert A(".8")*A(".26")**2 > A(".34")*(
        A(1)/7 + A("1.10")**2/160 + A("1.10")**4/320
    )
    return (Fraction("2.266")+Fraction(".349")-Fraction(".004")+Fraction(".34")
            +Fraction(".017")-2*Fraction(".78"))/10**6


def extra(h, t, charged, rad, z):
    """The central pairs use the smaller spacing coefficient 0.080."""
    err = (h.r + sum(v.rad() for v in h.p.entries())).upper()
    with interval(h.p.ncols() - 1):
        def univ(f):
            return C(M([f.p.tolist()[0]]), f.r) if isinstance(f, C) else C(f)

        t, w, z = map(univ, (t, rad, z))
        rows = [C(M([[v.mid() for v in row]])) for row in h.p.tolist()]
        a, rows = divide(rows, t)
        b, rows = divide(rows, t)
        c, q = divide(rows, t)
        r = sum(v.norm() for v in q)
        left = z.c < 0
        need = A(".99") - A("1.65") * z if left else A("4.48")
        a -= err + A("1e-6") * (15 * (1 - (z / 17)**4) + need)
        # Map [-1,1] to the positive central subinterval in the original X.
        y = (axes()[0] + 1) * (A("3.75") / 17) - 1

        def restrict(f):
            if left:
                return f
            u, v, p = C(1), y, C(0)
            for d in f.p.entries():
                p += d * u
                u, v = v, 2 * y * v - u
            return C(p, f.r)

        a, b, c, w = map(restrict, (a, b, c, w))
        w.positive("half width")
        Q = (c - A(".080") * w**2) * w - A(".03") * r
        Q.positive("central quadratic")
        m = (4 * a * Q - b**2 * w).positive("central discriminant")
        print("Central discriminant", m.str(8), flush=True)


def verify():
    global NX, NY
    if not __debug__ or flint.__version__ != "0.9.0":
        raise RuntimeError("Use python-flint 0.9.0 with assertions enabled.")
    with ctx.workprec(224):
        for lo, hi, NX, NY in [("-3.75", 0, 15, 15), (0, 17, 23, 21)]:
            print("Inner mean in", lo, "to", hi, flush=True)
            comparison(lo, hi)
    assert Fraction(".068") + Fraction(".026") * (
        1 - (Fraction("3.75") / 17) ** 2
    ) ** 3 > Fraction(".09")
    # Cost of the terminal hinge for a nonpositive inner mean.
    assert Fraction(".026") * (1 - (Fraction(".26") / 17) ** 2) ** 3 > Fraction(".0259")
    assert Fraction(".0039") * (Fraction("7.30") - Fraction("6.5385")) ** 2 > Fraction(
        ".014"
    ) * Fraction(".13")
    with ctx.workprec(224):
        terminal()
        floor = Fraction(".16691") + five_edges()
    assert floor == Fraction(".166911408")
    print("Conditional floor given the analytic comparisons: 0.166911408")


if __name__ == "__main__":
    verify()
