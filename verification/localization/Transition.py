"""Scalar implications checked independently from the archived programs.

The Gaussian experiment is unshifted. The input inequalities are proved in
the references in Localization.pdf. Real-ball inequalities use strict tests.
"""

from decimal import Decimal as D
from fractions import Fraction as F
from flint import arb as R, ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")
ctx.prec = 224


def x(t):
    return t if isinstance(t, R) else R(str(t))


def q(t):
    return (x(t) / R(50).sqrt()).erfc() / 2


def density(t):
    return (-(x(t) ** 2) / 50).exp() / (R.pi() * 50).sqrt()


def hazards(t):
    return density(t) / q(t)


def decimal(a):
    return a.str(13)


def show(label, *xs):
    print(label, *(decimal(t) for t in xs))


# Uniform chord and rounding bounds. Same-type endpoint knots only.
marks = [22, 26, 30, 34, 40, 44, 48, 52, 54, 56, 58, 60, 62, 64, 68]
quadratic = [
    3624,
    3580,
    3528,
    3466,
    3347,
    3200,
    3050,
    2770,
    2460,
    2200,
    1980,
    1780,
    1070,
    1070,
    1070,
]
for m, c in zip(marks, quadratic, strict=True):
    for h, threshold in [("3.5", ".34"), ("4", ".48")]:
        assert F(min(m, 62), 200) + F(c, 100000) * F(h) ** 2 > F(threshold)
for h, t in [(F("3.5"), F(".34")), (F(4), F(".48"))]:
    assert F(".04") * h * h - F(".08") * (h + F("1.4")) / 4 > t
assert F(".112") ** 2 / (4 * (F("1.0195") - F("2.3") / 16 - F(".04"))) < F(".005")
a = F(".04")
cost = a / 1600 + a / (4 * 80**2) + F(".005") * (1 - F(1562399401, 1562500000))
assert cost == F(".0000268844168")
print("PASS cell crossings, offset four, lower floor and common rounding charge", cost)

# Both gains in the active early-departure proof are used separately.
assert F(".00085") / F(".17") == F(".005")
assert F(".17") - F(".00085") / (1 - F(".406")) < F(".1686")
assert (-x(".90")).exp() > x(".406")
assert F(".00475") * 4 / F(".17") > F(".1117")
assert F(".00182") * 4 / F(".155") > F(".0469")
print("PASS conditional mass consequences for initial and later occupations")


# Verify the endpoint price before and after restricting beta.
def price(late):
    c, a, rho_s = x(".08"), x(".04"), x(".219")
    target = x("4.1464")
    d = x(".000087")
    assert c * x("6.35") * x(".00017") + x("2e-7") < d
    if late:
        f0, f1, r0, r1, v = map(x, [".2156", ".2160", ".359", ".36002", ".00035"])
        j, k = target - x(".013"), target + x(".013")
    else:
        f0, f1, r0, r1, v = map(x, [".2152", ".2164", ".3586", ".3605", ".00042"])
        j, k = x("3.946"), x("4.611")
    assert r0 > x(".03212") * (k + (f1 + d) / c)
    assert f1 * r1 + v + x("1e-7") < x(".079")

    def endpoints(t, f, r, extra, s, delta):
        return (
            f * r
            + extra
            - x(".0185")
            + c * rho_s * (t - target)
            - a * s * (t + (f - delta) / c) ** 2
        )

    def low(t):
        return endpoints(t, f0, r0, -x("1e-7"), x(".03212"), -d)

    def high(t):
        return endpoints(t, f1, r1, v + x("1e-7"), x(".03112"), d)

    # Complete the square before clipping the maximizer.
    vertex = rho_s / x(".03112") - (f1 - d) / c
    point = vertex.max(j).min(k)
    upper = high(point)
    lower = low(j).min(low(k))
    bound = x(".0013" if late else ".0017")
    assert -bound < lower < upper < bound
    if not late:
        assert x(".00824") < x(".0185") + lower - c * rho_s * (k - target)
        assert x(".0185") + upper - c * rho_s * (target - j) < x(".025")
    show(
        "Fourth endpoint price residual " + ("refined" if late else "initial"),
        lower,
        upper,
    )


def odds(u, h):
    return (q(x(u) - x(h)) / q(x(u) + x("4.1464"))).log() - x("9.0255")


assert -x(".027") < odds("27.75", "3.653") < odds("27.90", "3.661") < x(".027")
assert hazards("32.52") < x("1.34")
assert 1 / (
    (x("9.0255") - x(".027") + x("1.34") * (x("3.946") - x("4.1464"))).exp() - 1
) < x(".00017")
price(False)
assert q("24.25") - q("31.66") > x("6e-7")
assert x(".27") * q("27.72") / (q("24.25") - q("31.66")) < x(".008")
assert x(".00824") + x(".04") * x("4.39") ** 2 > x(".04") * x("4.40") ** 2
assert x("35.80") + x(".056") + x("3.75") > x("39.60")
assert x(".03866") * x("8.65") < x(".34")
assert x(".546") * x(".03866") ** 2 < x(".000817")
print("PASS pre-budget fourth departure implications and provisional fifth width")

# Price of a continued comparison only. No changes to the physical inputs.
U = x(".166922310095540647682618268095951")
intercept = x(".16692231009554017384")
d = x(".08") * (x(".04") * q("39.50") + 4 * x("1.1") * x("2.6") * q("40.46"))
budget = U - intercept + d
assert d < x("2.7305e-16") and budget < x("7.469e-16")
b = (budget / x("7.1268e-8")).sqrt()
assert b < x(".0001024") < x(".000107")
assert (b + x(".00025")) / x("1.00493") < x(".00042")
assert b * x("1.238") + x(".018") < x(".01814")
show("Eleven-panel debit, budget and phase radius", d, budget, b)
assert (
    -x(".002")
    < odds("27.824", "3.6555") - x(".00017")
    < odds("27.828", "3.658")
    < x(".002")
)
price(True)
assert x("8.0707") - x("4.1464") - x(".004") > x("3.92")
assert x("8.077") - x("4.1464") + x(".004") < x("3.935")
assert min(x("4.65") + x(".056"), x("8.65") - x("3.935")) > x("4.70")
assert x("44.5947") + x(".056") + x("4.15") > x("48.80")
assert x("44.625") + x(".152") + x("4.40") < x("49.18")
assert x(".03854") * x("9.50") < x(".367")
assert x(".357") * x(".03854") ** 2 < x(".000531")
assert q("48.80") / (q("40.386") - q("48.80")) < x("2.56e-7")
assert q("48.78") / (q("40.385") - q("48.78")) < x("2.63e-7")
print(
    "PASS refined distance, artificial cap exclusions and sixth coverage implications"
)

l = D(".166922310095540647682618176")
u = D(".166922310095540647682618268095951")
assert u - l == D("9.2095951e-26")
print("Exact reported upper minus lower", u - l)

# Conditions for invoking the rank inequality on the unmodified thirteen groups.
for A, eps, loss in [
    ("20", ".036", ".032"),
    ("32.11", ".018", ".031"),
    ("41", ".016", ".027"),
]:
    radius = x(A)
    ratio = (-6 * (radius + 3) / 25).exp()
    log_bound = x(eps) * (radius / 25 + 1 / radius) * (1 + ratio) / (1 - ratio)
    if A == "41":
        assert log_bound / x(eps) < x("1.66448")
        assert (x(".016") * x("1.66448")).exp() - 1 < x(".027")
    assert log_bound.exp() - 1 < x(loss)
    show("Relative mass error, A = " + A, log_bound.exp() - 1)
assert x("31.973") - x("31.966") < x(".016") and x("31.979") - x("31.971") < x(".016")
assert x("40.375") - x("40.3597") < x(".016") and x("40.385") - x("40.37") < x(".016")
assert x("40.385") - x("31.966") < x("8.43") and x("48.78") - x("40.3597") < x("8.43")
for lo, hi, u, v in [
    ("36.0051", "36.0052", "35.8947", "35.905"),
    ("44.7250", "44.7251", "44.5947", "44.625"),
]:
    assert x(lo) - x(".0005") - x(v) > x(".0985")
    assert x(hi) + x(".0005") - x(u) < x(".132")
assert x(".039") * 25 / 31 < x(".032")
assert 1 / x("1.8") - 4 / (x("7.2").exp() - 1) > x(".55")
assert x(".039") * (x("8.43") - x(".55")) - x(".0985") < x(".21")
assert x(".132") + x(".032") < x(".21")
print("PASS final fixed-mass restriction, action and rank tolerances")
