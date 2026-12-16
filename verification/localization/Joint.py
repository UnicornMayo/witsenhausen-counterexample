"""Second G.1 enclosure of the joint reconstruction, for the original Gaussian law.

Run with Python 3.12, python-flint 0.9.0 and -B. The historical source,
Gaussian kernel, coarse inputs and moment updates are shared. This file
rebuilds both wings' reference calculations, the finite-difference system
and its projections. See Joint.md for the dependency boundary.
"""

from pathlib import Path
import json
import sys
from types import SimpleNamespace as Bag
from flint import arb as R, arb_mat as Matrix, arb_poly as P, ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")
root = Path(__file__).resolve().parents[1] / "retained"
sys.path.insert(0, str(root / "checks"))
import two_boxes as b


def r(t):
    return t if isinstance(t, R) else R(str(t))


zero, one, cost = R(0), R(1), r(".08")


def hull(xs):
    return min(x.lower() for x in xs).union(max(x.upper() for x in xs))


def times(a, x):
    return hull([u * v for u in (a.lower(), a.upper()) for v in (x.lower(), x.upper())])


def scalar(x, z):
    if isinstance(z, R):
        return times(x, z)
    return Matrix([[times(x, a) for a in z.entries()]])


def col(xs):
    return Matrix([[x] for x in xs])


def entries(a):
    return a.entries()


def stack(rows):
    return Matrix([entries(x) for x in rows])


def meet(X, Y):
    return [b.cap(x, y) for x, y in zip(X, Y, strict=True)]


def upper(x):
    return abs(x).upper()


def interval(a, c):
    return r(a).union(r(c))


def around(x):
    return R(0, upper(x))


def model(n):
    # Projections use the linear coefficients of the affine switches and means.
    dimension = 2 * (n + 4)
    E = [Matrix([[int(i == j) for j in range(dimension)]]) for i in range(dimension)]
    idx = [0, 2 * n]
    wings = []
    projection = []
    for j, count in zip(idx, [n, 4]):
        D = E[j : j + count]
        K = E[j + count : j + 2 * count]
        U = [0 * D[0]]
        for row in D:
            U.append(U[-1] + row)
        Q = [(U[i] + U[i + 1]) * (one / 2) + K[i] for i in range(count)]
        projection.extend(Q + U[1:])
        wings.append(Bag(begin=j, n=count, U=U, D=D, K=K, Q=Q))
    for w, t in zip(wings, wings[::-1]):
        # First and last panel use the same shared center and a frozen terminal distance.
        w.left = [-t.Q[0]] + w.Q
        w.length = [y - x for x, y in zip(w.left, w.Q + [w.U[-1]])]
    return wings, stack(E), stack(projection)


def bound(poly, x):
    mid = x.mid()
    return poly(P([mid, 1]))(x - mid)


def predictions(n):
    cuts, _ = b.polys()
    x = P([0, 1])
    mean = [
        [6537133, 1014331, 2160, -13, -1],
        [13254945, 1054884, 4009, -37, -2],
        [20309492, 1117024, 5478, -63, -2],
        [27825384, 1196013, 6607, -88, -2],
    ]
    refs = []
    for o, h in [(1, n), (-1, 4)]:
        U = [o * x] + [P(q)(o * x) * r("1e-6") for q in mean[:h]]
        Q = [q(o * x) for q in cuts[:h]]
        D = [u - v for u, v in zip(U[1:], U)]
        K = [q - (u + v) * (one / 2) for q, u, v in zip(Q, U, U[1:])]
        refs.append(Bag(o=o, U=U, Q=Q, D=D, K=K))
    return refs


def axes(refs, S, X):
    out = []
    for p, a in zip(refs, S):
        U, Q, D, K = [
            [bound(poly, X) for poly in block] for block in (p.U, p.Q, p.D, p.K)
        ]
        out.append(Bag(U=U, Q=Q, D=D, K=K))
    for t, z, a, base, opp in zip(out, out[::-1], S, refs, refs[::-1]):
        t.x = [-z.Q[0]] + t.Q
        t.L = [
            bound(left - right, X)
            for left, right in zip(base.Q + [base.U[-1]], [-opp.Q[0]] + base.Q)
        ]
        t.L[-1] += a.alpha
    return out


def panel(x, l):
    # Gaussian panel distances, log mass and derivatives for translation/extension.
    assert l > 0
    g, w, A, B = b.source(x, l)
    v = b.variance(x, l) / 25
    left = b.cap(A * g, 1 - v - w * B, interval(0, 1))
    right = b.cap(B * w, 1 - v - g * A, interval(0, 1))
    return Bag(g=g, w=w, A=A, B=B, nu=v, left=left, right=right)


def tangent(refs, S, X):
    # A direct directional calculation in (switch,mean) variables.
    locations = axes(refs, S, X)
    for p, t in zip(refs, locations):
        t.du, t.dq, t.dd, t.dk = [
            [bound(poly.derivative(), X) for poly in group]
            for group in (p.U, p.Q, p.D, p.K)
        ]
    for a, t, z in zip(S, locations, locations[::-1]):
        start = [-z.dq[0]] + t.dq
        lengths = [v - u for u, v in zip(start, t.dq + [t.du[-1]])]
        panels = [panel(x, l) for x, l in zip(t.x, t.L)]
        dg = [p.right * h - p.nu * dx for dx, h, p in zip(start, lengths, panels)]
        dw = [h - g for h, g in zip(lengths, dg)]
        t.P = panels
        t.dw, t.dg = dw, dg
        u = a.T
        slope = zero
        h = a.n
        t.sites = [(zero, zero)] * (h + 1)
        t.inner = [(zero, zero)] * (h + 1)
        t.eq = [None] * h
        for i in reversed(range(h)):
            p, q = panels[i : i + 2]
            l = b.geo.ell(t.Q[i], t.L[i], t.L[i + 1])
            dl = (p.w + q.g) * t.dq[i] / 25 + p.A * lengths[i] - q.B * lengths[i + 1]
            c = t.D[i] / 2 - t.K[i]
            H = u + cost * (c - q.g) + around(r("2e-7"))
            dH = slope + cost * (t.dd[i] / 2 - t.dk[i] - dg[i + 1])
            assert H > 0
            tau, la, eta = a.corr[i]
            assert tau > 0 and la > 0 and eta > 0
            F, v, w = b.stats(t.D[i], l)

            def deriv(obj):
                return obj[1] * t.dd[i] + obj[2] * dl

            t.eq[i] = (F[0] + tau.log() - H.log(), deriv(F) - dH / H)
            u = H * (-l).exp()
            slope = (dH - H * dl) * (-l).exp()
            t.inner[i] = (
                u * v[0] * (la / tau),
                (slope * v[0] + u * deriv(v)) * (la / tau),
            )
            t.sites[i + 1] = (
                H * w[0] * (eta / tau),
                (dH * w[0] + H * deriv(w)) * (eta / tau),
            )
    result = []
    for a, t, z in zip(S, locations, locations[::-1]):
        result.extend(t.eq)
        t.sites[0] = z.inner[0]
        V = [
            u[0] + v[0] + y + around(r("1e-7"))
            for u, v, y in zip(t.sites, t.inner, a.v)
        ]
        dV = [u[1] + v[1] for u, v in zip(t.sites, t.inner)]
        for i in range(a.n):
            p, q = t.P[i : i + 2]
            s = a.cols[i][1] * p.w
            l = a.cols[i + 1][0] * q.g
            f = cost * (t.D[i] * t.K[i] - (s * p.w - l * q.g) / 2) + V[i] - V[i + 1]
            derivative = (
                cost
                * (t.dd[i] * t.K[i] + t.D[i] * t.dk[i] - s * t.dw[i] + l * t.dg[i + 1])
                + dV[i]
                - dV[i + 1]
            )
            result.append((f, derivative))
    y, dy = zip(*result)
    return col(y), col(dy)


def divided(rows, colnum, factors):
    values = []
    for v, f in zip(rows, factors, strict=True):
        t = v[0, colnum]
        assert t > 0
        # Only the diagonal entry loses all dependence after division.
        values.append(
            [x / t if j != colnum else one for j, x in enumerate(v.entries())] + [f / t]
        )
    return [hull(list(vals)) for vals in zip(*values)]


def linearize(refs, S, wings, X):
    loc = axes(refs, S, X)
    for a, w, s in zip(S, wings, loc):
        other = S[1] if a is S[0] else S[0]
        centers = [-other.t[0]] + a.t
        panels = [
            panel(x.union(y), l.union(u)) for x, y, l, u in zip(centers, s.x, a.ac, s.L)
        ]
        h = a.n
        zeroRow = w.D[0] * 0
        DG = [dv * p.right - dx * p.nu for dx, dv, p in zip(w.left, w.length, panels)]
        DW = [
            dv * (1 - p.right) + dx * p.nu
            for dx, dv, p in zip(w.left, w.length, panels)
        ]
        dU = zeroRow
        w.inbound = [zeroRow] * (h + 1)
        w.outbound = [zeroRow] * (h + 1)
        w.net = [None] * h
        w.rows = [None] * h
        w.gaps = []
        reference = a.T
        refpanels = [panel(x, y) for x, y in zip(s.x, s.L)]
        for i in reversed(range(h)):
            p, q = panels[i : i + 2]
            ell = b.geo.ell(s.Q[i], s.L[i], s.L[i + 1])
            H0 = (
                reference
                + cost * (s.D[i] / 2 - s.K[i] - refpanels[i + 1].g)
                + around(r("2e-7"))
            )
            reference = H0 * (-ell).exp()
            assert H0 > 0 and a.f[i] > 0
            m = interval(
                (a.f[i].lower() * H0.lower()).sqrt(), (a.f[i].upper() + H0.upper()) / 2
            )
            d = w.D[i]
            k = w.K[i]
            dl = w.Q[i] * ((p.w + q.g) / 25) + w.length[i] * p.A - w.length[i + 1] * q.B
            # Collect common increments before forming their interval bounds.
            next_r = (w.D[i + 1] * (one / 2) + w.K[i + 1]) if i + 1 < h else zeroRow
            dh = (
                dU
                + (
                    w.U[i] * q.nu
                    + d * ((1 + q.nu - q.right) / 2)
                    - k * q.left
                    - next_r * q.right
                )
                * cost
            )
            G = a.l[i].union(ell)
            K, P, left, right, ld, le, rd, re = b.point(a.d[i].union(s.D[i]), G)
            slope = d * K - dl * P
            endpoints = [m.lower(), m.upper()]
            w.rows[i] = divided(
                [dh + slope * y for y in endpoints],
                w.begin + i,
                [-c for c in endpoints],
            )
            tau, la, eta = a.corr[i]
            # The ratio of logarithmic means lies between endpoint ratios.
            u = (-G).exp()
            L = scalar(left, la / tau)
            Rr = scalar(right, eta / tau)
            v = scalar(u, L)
            dU = scalar(u, dh - scalar(m, dl))
            w.inbound[i] = scalar(L, dU + scalar(scalar(m, u), d * ld + dl * le))
            w.outbound[i + 1] = scalar(Rr, dh + scalar(m, d * rd + dl * re))
            w.net[i] = scalar(v - Rr, dh) + scalar(
                m,
                d * (scalar(v, ld) - scalar(Rr, rd))
                + dl * (scalar(v, le - 1) - scalar(Rr, re)),
            )
        for i in range(h):
            p, q = panels[i : i + 2]
            gain = DW[i] * (p.w * a.cols[i][1]) - DG[i + 1] * (q.g * a.cols[i + 1][0])
            move = w.D[i] * a.k[i].union(s.K[i]) + w.K[i] * a.d[i].union(s.D[i])
            w.gaps.append((move - gain) * cost)
    rows = []
    for w, t in zip(wings, wings[::-1]):
        rows.extend(w.rows)
        w.outbound[0] = t.inbound[0]
        for i in range(w.n):
            row = w.gaps[i] + w.net[i] + w.outbound[i] - w.inbound[i + 1]
            rows.append(divided([row], w.begin + w.n + i, [one]))
    return Matrix([q[:-1] for q in rows]), Matrix(
        [
            [q[-1] if i == j else zero for j in range(len(rows))]
            for i, q in enumerate(rows)
        ]
    )


def split(refs, S, X, count):
    # The exact real midpoints lie in the balls below.
    rad = X.rad() / count
    out = []
    for i in range(count):
        z = X.mid() + (2 * i + 1 - count) * rad
        f, _ = tangent(refs, S, z)
        _, df = tangent(refs, S, z + around(rad))
        out.append((-f, -df, around(rad)))
    return out


def residual(M, parts):
    columns = [entries(M * q + (M * d) * t) for q, d, t in parts]
    return col([hull(list(xs)) for xs in zip(*columns, strict=True)])


def update(A, refs, model0, parts, cycles):
    S, X = A.S, A.B
    wings, E, M = model0
    b.update(S)
    b.force(S)
    b.update(S)
    samples = split(refs, S, X, parts)
    guess = axes(refs, S, X)
    start = [a - v for t, w in zip(S, guess) for a, v in zip(t.d + t.k, w.D + w.K)]
    error = meet(A.z, start) if A.z else start
    pos = A.p
    for _ in range(cycles):
        for a in S:
            for i in range(a.n):
                a.f[i] = b.cap(a.f[i], times(a.corr[i][0], b.point_box(a.d[i], a.l[i])))
        J, T = linearize(refs, S, wings, X)

        # C is an arbitrary, exactly dyadic preconditioner.
        def midpoint(A):
            return Matrix(
                [[A[i, j].mid() for j in range(A.ncols())] for i in range(A.nrows())]
            )

        C = midpoint(midpoint(J).inv())
        center = residual(C * T, samples)
        A.systems += 1
        for j in range(4):
            error = meet(error, entries(center + (E - C * J) * col(error)))
        v = entries(residual((M * C) * T, samples) + (M - (M * C) * J) * col(error))
        pos = meet(pos, v) if pos else v
        for a, p, w in zip(S, guess, wings):
            k, h = w.begin, w.n

            def move(vals, prediction, vector, offset):
                return meet(
                    vals,
                    [
                        x + v
                        for x, v in zip(
                            prediction, vector[offset : offset + h], strict=True
                        )
                    ],
                )

            a.d = move(a.d, p.D, error, k)
            a.k = move(a.k, p.K, error, k + h)
            a.t = move(a.t, p.Q, pos, k)
            a.q = a.t
            a.u[1:] = move(a.u[1:], p.U[1:], pos, k + h)
        b.update(S)
        b.force(S)
        b.update(S)
    A.z = error
    A.p = pos


def single(n, l, u, central):
    refs = predictions(n)
    A = b.state(n, interval(l, u))
    A.systems = 0
    structure = model(n)
    for j, parts in enumerate([4] * 4 if central else [4, 8, 12]):
        A.V = b.store_traces(A, A.V)
        assert all(m[1] < r(".01") and m[5] > 0 for m in A.V)
        update(A, refs, structure, parts, 4 if j == 0 else 2)
        if n == 3:
            b.closer(*A.S)
            A.B = b.cap(A.B, A.S[0].u[0])
            b.update(A.S)
    measured = [max(upper(A.p[i]), upper(A.p[2 * n + i])) for i in range(2)]
    print(
        "Initial beta",
        l,
        u,
        "right spacings",
        n,
        "joint systems",
        A.systems,
        "upper",
        A.B.upper().str(10),
        flush=True,
    )
    obs = [poly for p in refs for poly in p.Q + p.U[1:]]
    if not central:
        print("Projected errors", *(x.str(10) for x in measured), flush=True)
        assert measured[0] < r(".00421") and measured[1] < r(".00855")
        assert n == 4 or A.B < r("3.35")
        t = A.B + around(r(".006"))
        assert r(".05") < t < r("3.38")
        assert n == 4 or t > r("1.64")
        report_motion(A, t, refs, structure[0])
        return
    trial = json.loads((root / "proof/Ordinary-lower/match/trial.json").read_text())
    displacements = []
    for i, t in enumerate(trial[:4]):

        def crossing(o):
            return P([r(t["r"]), r("1.00493") * o * r(t["speed"])])

        displacements.append(
            max(
                upper(bound(p.Q[i] - crossing(p.o), A.B) + A.p[w.begin + i])
                for p, w in zip(refs, structure[0])
            )
        )
    print("Central errors", *(e.str(10) for e in displacements))
    assert all(
        x < r(e) for x, e in zip(displacements, [".0002", ".0004", ".0006", ".0023"])
    )
    b.readouts(A, obs, trial)
    b.prices(False)
    print("PASS unconditional reconstruction inputs", flush=True)
    # A distinct implication requiring the later eleven-panel budget.
    A.B = b.cap(A.B, interval(0, ".00042"))
    A.S[0].u[0] = b.cap(A.S[0].u[0], A.B)
    for arm in A.S:
        arm.end = b.cap(arm.end, r(trial[4]["r"]) + around(r(".01814")))
    update(A, refs, structure, 4, 1)
    for a in A.S:
        H, rho, sigma, v = b.pressure(a)
        assert r(".2156") < H < r(".2160") and r(".359") < rho < r(".36002")
        assert r(".03112") < sigma < r(".03212") and v < r(".00035")
        assert r("27.824") < a.u[-1] < r("27.828") and r("3.6555") < a.d[-1] / 2 - a.k[
            -1
        ] < r("3.658")
        assert upper(a.u[-1] + r("4.1464") - r(trial[4]["r"])) + r(".000133") < r(
            ".0023"
        )
    b.fourth_odds()
    b.prices(True)
    print("PASS implication from the later eleven-panel budget")


def report_motion(A, t, refs, wings):
    F, C = b.polys()
    dims = []
    for a, p, w in zip(A.S, refs, wings):
        z = t * p.o
        for i in range(a.n):
            radius = upper(A.p[w.begin + i]) + r(".006") * upper(
                bound(F[i].derivative(), z)
            )
            assert radius < r(".036") and (upper(bound(F[i], z)) + radius) * radius < r(
                ".72"
            )
        for i in range(a.n + 1):
            e = A.p[w.begin + w.n + i - 1] if i else zero
            off = (
                bound(p.U[i] - C[i](P([0, p.o])), A.B)
                + e
                + around(r(".006") * upper(bound(C[i].derivative(), z)))
            )
            action = upper(off + p.o * A.V[4 + p.o * i][0])
            dims.append(action)
            assert action < r(".208")
        if a.n == 4:
            distance = bound(F[4] - C[4], z) - off
            assert distance > 0 and a.alpha - distance > r(".2503")
        else:
            assert a.alpha > r("3.68")
    print("PASS switch motion, coverage, maximum action error", max(dims).str(10))


if __name__ == "__main__":
    assert ctx.prec == 192
    assert sys.argv[1:] in ([], ["--wide"])
    if sys.argv[1:]:
        ctx.prec = 256
    print("Working precision", ctx.prec, "bits")
    for args in [
        (4, ".057", "1.65", False),
        (3, "1.65", "3.67", False),
        (4, "0", ".057", True),
    ]:
        single(*args)
    assert (
        b.report["evaluations"] == 61
        and not b.der.post_launch
        and not b.der.counts["raised"]
    )
    print(
        "PASS independent finite differences, projections and 61 shared moment updates"
    )
