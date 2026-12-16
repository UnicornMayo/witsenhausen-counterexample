"""Bound curvature in the tangent to the thirteen-panel trial.

Run python3 -B trial_tangent.py /path/to/article. Standard library only.
The article's analytic price proof and phase_debit.py supply the three
scalar price bounds. This script checks the new arithmetic, the real
trial derivative estimates and the two JSON inputs used here. No article
code is executed. Run phase_debit.py separately to verify the prices.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path
import json
import sys


def data(source, name, digest):
    raw = (source / "verification/price/I67/data" / name).read_bytes()
    assert sha256(raw).hexdigest() == digest
    return json.loads(raw)


def legendre_bound(row, k):
    # P_n^(k)(1) and the nonnegative cosine expansion.
    return sum(abs(Q(v)) * factorial(i+k) /
               (2**k * factorial(k) * factorial(i-k))
               for i, v in enumerate(row) if i >= k)


def trial(source):
    base = data(source, "base.json",
                "0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41")
    motion = data(source, "motion.json",
                  "b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc")
    B = Q("2e-7")
    cuts = list(map(Q, base["cuts"][3:17]))
    # The two outer panels are restricted affinely at zero.
    assert cuts[0] < Q("-48.78") and cuts[-1] > Q("48.78")
    cuts[0], cuts[-1] = Q("-48.78"), Q("48.78")
    speeds = [Q(motion["cuts"][min(abs(i-9), abs(i-10))]) if 3 < i < 16
              else Q(0) for i in range(3, 17)]
    assert len(cuts) == len(speeds) == 14
    assert all(0 <= v <= Q("1.5") for v in speeds)
    assert all(abs(x)+B*v < 49 for x, v in zip(cuts, speeds))
    assert all(6+3*B < y-x < 9-3*B for x, y in zip(cuts, cuts[1:]))
    centers, radii = [], []
    for i in range(3, 16):
        row = base["pieces"][i]["coefficients"]
        vel = motion["cs"][abs(i-9)]
        c = [legendre_bound(row, j) for j in range(4)]
        d = [legendre_bound(vel, j) for j in range(4)]
        # Restriction composes the base row with an affine map whose
        # slope is <= 1. The original velocity row is unchanged.
        assert all(x < Q(y) for x, y in zip(d, ["1.5", ".002", ".001"]))
        assert c[0]+B*d[0] < 45 and c[1]+B*d[1] < Q(".15")
        assert c[2]+B*d[2] < Q(".01") and c[3]+B*d[3] < Q(".002")
        centers.append(Q(row[0]))
        radii.append(c[0]-abs(centers[-1])+B*d[0])
    for i in range(12):
        gap = centers[i+1]-centers[i]
        err = radii[i+1]+radii[i]
        assert 6+err < gap < Q("9.5")-err
    print("PASS trial coefficients, lengths, speeds and jumps")


def gaussian_moments():
    # Exact absolute majorants for gamma^(k)/gamma on [-49,49].
    c = [Q(1), Q(49, 25)]
    for k in range(1, 4):
        c.append((49*c[-1]+k*c[-2])/25)
    assert all(x <= 2**k for k, x in enumerate(c))
    for k in range(1, 5):
        assert 3**k + Q(k, 2)*3**(k-1) <= Q("3.5")**k
    # Standard normal moments of the probabilists' Hermite polynomials.
    def multiply(a, b):
        out = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] += x*y
        return out
    p, old = [1], []
    for k in range(1, 7):
        nxt = [0]+p
        for j, x in enumerate(old):
            nxt[j] -= (k-1)*x
        p, old = nxt, p
        for N, H in [(6, 2), (12, 3)]:
            r = 2*((N+2*k-1)//(2*k))  # least even integer >= N/k
            raised = [1]
            for _ in range(r):
                raised = multiply(raised, p)
            moment = sum(raised[j]*prod(range(1, j, 2))
                         for j in range(0, len(raised), 2))
            assert 0 < moment <= H**(k*r)
    print("PASS Gaussian derivatives and Hermite moments")


def derivatives():
    V = Q("1.5")
    x1 = V
    x2 = 2*(V**2+x1**2)
    x3 = 4*(V**3+x1**3)+6*x1*x2
    assert x2 <= 9 and x3 <= 108
    u1 = (x1+V)/3
    u2 = (x2+2*V*u1)/3
    u3 = (x3+3*V*u2)/3
    assert u1 <= 1 and u2 <= 4 and u3 <= 42
    assert V+Q(".15")*u1 < 2
    assert 2*Q(".002")*u1+Q(".01")*u1**2+Q(".15")*u2 < 1
    assert (Q(".002")*u1**3+3*Q(".01")*u1*u2+Q(".15")*u3
            +3*Q(".001")*u1**2+3*Q(".002")*u2 < 7)
    # Primitive integrand P=(S-X)L/2, all partials up to order two.
    h = Q("4.5")
    assert max(95*h, (h+Q(".15"))*h, Q(".01")*h, 3*h+95*V,
               (V+Q(".002"))*h+(h+Q(".15"))*V, 2*3*V) < 500
    prim3 = 500*(3*u1+3*u1**2+u1**3+3*u2+3*u1*u2+u3)
    move3 = 6*(2+V)*(1+x2)+2*95*(7+x3)
    assert (2*prim3+move3)/25 < 4000
    assert 2*(7+x3)/25 < 10
    # G=N/p, where N is the unnormalized conditional noise moment.
    C = [1]
    for j in range(1, 5):
        C.append(1+sum(comb(j, k)*C[j-k] for k in range(1, j+1)))
    assert C == [1, 2, 6, 26, 150]
    W = Q("3.5")
    assert W+3*V == 8
    obs4 = 4*(W+2*V)**4*sum(comb(4, i)*C[i] for i in range(5))
    move4 = (95**2*W**4+8*95*3*W**3+12*9*W**2)/25
    assert move4+obs4 < 2200000
    def risk(j, k):
        D = sum(comb(j, i)*C[i]*C[j-i] for i in range(j+1))
        return 3**(k+2)*8**j*(D+2*C[j]+2*(j == 0))
    def third(k):
        return (sum(comb(3, i)*2**i*risk(3-i, k+i) for i in range(4))
                +3*(risk(1, k+1)+2*risk(0, k+2))+7*risk(0, k+1))
    assert third(0) == 1223271 and third(1) == 3669813
    assert 12*(third(0)+4000)**2+(third(1)+10)**2 < 6000000**2
    print("PASS real derivatives of trial cost and gradients")


def curvature():
    # Three bounds from the price proof and phase_debit.py.
    debit0, debit2 = Q("9.054e-28"), Q("3.457e-11")
    gap = Q("5.573e-27")-Q("4.57e-27")
    slope = Q("1.08459e-7")
    b, step = Q("4e-8"), Q("1e-7")
    assert b < step and b+step < Q("2e-7") < Q(".000247")
    assert Q("31.25")*25/Q("9.5") > 80
    c0, c2 = Q("3.37e-15"), Q("6.58e-7")
    assert debit0 <= 80*c0**2 and debit2 <= 80*c2**2
    assert c0+c2*b < Q("3e-14")
    # gamma(0)<.08 since pi>3.14. One inward unit has mass > gamma/3.
    assert 25*2*Q("3.14")*Q(".08")**2 > 1
    assert (1-Q(1, 1+2+2))/2 > Q(1, 3)
    assert Q("4.5")**2*12*Q(".08")+15**2 < 16**2
    # Weighted norms are comparable via exp(3.5*step/2).
    assert 1/(1-Q("3.5")*step/2) < Q("1.001")
    der = Q("1.001")*(c0/step+c2+6000000*step**2/6)
    assert (der+7*Q("3e-14"))/2 < Q("3.6e-7")
    probe = Q("1e-8")
    base = slope-gap/probe**2-2200000*probe**2/24
    for width, threshold in [(b, "1.075e-7"), (Q("1e-10"), "1.0843e-7")]:
        lower = base-2200000*width**2/4-8*Q("3e-14")
        assert lower > Q(threshold)
    print("PASS |K(e,v)| < 3.6e-7 ||v|| on |b| <= 4e-8")
    print("PASS K(e,e) > 1.075e-7 on |b| <= 4e-8 and > 1.0843e-7 on |b| <= 1e-10")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run python3 -B trial_tangent.py /path/to/article with assertions enabled")
    trial(Path(sys.argv[1]))
    gaussian_moments()
    derivatives()
    curvature()
