"""Check allocation, cells and interpolation domain independently of the evaluator."""

from fractions import Fraction as F
from flint import arb as A, ctx

ctx.prec = 256


def exact(x):
    return A(x.numerator) / x.denominator


def q(x):
    return (exact(x) / A(50).sqrt()).erfc() / 2


x0 = F("48.8")
edges = [x0 + F(j, 25) for j in range(141)]
tails = [q(z) for z in edges]


def w(x):
    return max(F(".06"), 1 - F(".21") * (x - F("49.44")))


W = [w((l + r) / 2) for l, r in zip(edges, edges[1:])]
pieces = [exact(ww) * (l - r) for ww, l, r in zip(W, tails, tails[1:])]
assert edges[26] == F("49.84") and edges[-1] == F("54.4")
for N, R in [(25, "40.3748"), (100, "40.37179")]:
    m = q(F(R)) - q(F("48.78"))
    low = A(100)
    high = A(0)
    count = 0
    for cell in range(27):
        for j in range(N if cell < 26 else 1):
            left = edges[cell] + F(j, 25 * N)
            right = left + (F(1, 25 * N) if cell < 26 else 0)
            stop = edges[cell + 1]
            assert left <= right <= stop
            first = w((right + stop) / 2)
            weights = [first] + W[cell + 1 :]
            assert all(k > 0 for k in weights)
            tail = sum(pieces[cell + 1 :])
            # Direct sum over both members of the split and all following full cells.
            bridge = q(left) - q(right)
            remainder = q(right) - q(stop)
            Z = exact(first) * (bridge + remainder) + tail
            Z2 = exact(first) * (q(left) - tails[cell + 1]) + tail
            assert Z.overlaps(Z2) and Z > 0
            assert left == right or bridge > 0
            assert right == stop or remainder > 0
            assert left == right or (exact(first) * remainder + tail) / Z < 1
            # Increasing ratio in w means it suffices to check the minimum and maximum.
            a = (exact(min(weights)) * m / Z).log()
            b = (exact(max(weights)) * m / Z).log()
            assert a > A("11.8") and b < A("17.7")
            low = min(low, a.lower())
            high = max(high, b.upper())
            count += 1
    print(
        "subdivision",
        N,
        "partitions",
        count,
        "log ratios enclosed by",
        low.str(10),
        high.str(10),
    )
