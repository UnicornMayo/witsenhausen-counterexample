"""All three switch brackets using the two occupation calculations.

In Continue.py call check_fifth(f, gd, gl) or check_sixth(f, gd, gl)
after moments(d, L) in occupation(i), for i=5 or 6 respectively.
Running this file alone evaluates those two inputs.
All bounds after the initial enclosure use exact rational arithmetic.
"""
from fractions import Fraction as Q
from flint import arb

if not __debug__:
    raise RuntimeError("Assertions are required.")


def row(values):
    return tuple(map(Q, values.split()))


def derivative_bounds(domain, probs, slopes):
    # Appendix D.3 on the rectangle containing the tests and occupation point.
    x, y, j, k = row(domain)
    p, P = row(probs)
    a, A, h, H = row(slopes)
    assert x > 7 and 0 < j < k < x*x/4
    lo, hi = 1/(y*y), 1/(x*x)  # delta = 1/d^2
    # Conditional on |s|, the mean is -|s| tanh(delta L |s|).
    # The comparison used in D.3 gives E_V s^2 < 7/2.
    assert Q(1, 2) - hi*k > p
    assert Q(1, 2) - lo*j + Q(7, 2)*hi*hi*k < P
    # p < p_V <= p_W <= 1/2 and p_V < P. Bound b_W and b_V separately.
    b, B = p*(1-p), Q(1, 4)+hi
    v, V = p*(1-p)+lo-Q(7, 2)*hi*hi, P*(1-P)+hi
    # (log F)_L = p_V - 2 delta (p_W-p_V)/(b_W-2 delta).
    assert b > 2*hi and p - 2*hi*(Q(1, 2)-p)/(b-2*hi) > h and P <= H
    # -(log F)_d = d (b_V-5 delta+2 delta^2/b_W)/(1-2 delta/b_W).
    assert x*(v-5*hi+2*lo*lo/B)/(1-2*lo/B) > a
    assert y*(V-5*lo+2*hi*hi/b)/(1-2*hi/b) < A


def line(d, odds):
    """Enclose F and E by integrating along this segment from (8.07,9.025)."""
    assert Q("8.054") <= d <= Q("8.094") and Q("8.9795") <= odds <= Q("9.0715")
    x, y = d-Q("8.07"), odds-Q("9.025")
    dpart = (-Q("1.64")*x, -Q("1.54")*x)
    lpart = (Q(".338")*y, Q(".371")*y)
    lo, hi = min(dpart)+min(lpart), max(dpart)+max(lpart)
    # At fraction t of the segment the log change lies in [t*lo,t*hi].
    # Apply 1+z <= exp(z) <= 1/(1-z) for z < 1.
    assert -1 < lo <= hi < 1
    fmin = Q(".255049")*(1+lo)
    fmax = Q(".255051")/(1-hi)
    assert Q(".249") < fmin <= fmax < Q(".258")
    # Thus .249 < F < .258 on the whole segment. For decreasing d,
    # L also decreases, so f_d = -F suffices. Otherwise use f_L/f <= 1/2.
    if x < 0:
        assert y <= 0 and Q(".146")-Q(".258")*x < Q(".151")
    else:
        assert Q(".146")/(1-max(y, 0)/2) < Q(".151")
    # E_d = F_L - F and E_L = (F + 2f/d)/d.
    assert Q(".249")*(1-Q(".371")) > Q(".156")
    assert Q(".258")*(1-Q(".338")) < Q(".171")
    assert (Q(".258")+2*Q(".151")/8)/8 < Q(".038")
    dpart = (-Q(".171")*x, -Q(".156")*x)
    lpart = (0, Q(".038")*y)
    emin = Q(".090162")+min(dpart)+min(lpart)
    emax = Q(".090164")+max(dpart)+max(lpart)
    return fmin, fmax, emin, emax


def bracket(name, dminus, dplus, height, radius, j, ray, means, alphas, etas, margin):
    # The measured inputs and error allowances are those of the two tests
    # at T. Use the less favorable force and price bound at each test.
    for i, (sign, d) in enumerate([(-1, dminus), (1, dplus)]):
        odds = Q("9.0255")+sign*radius
        fmin, fmax, emin, emax = line(d, odds)
        force, risk = (fmin, emin) if sign < 0 else (fmax, emax)
        z = Q("4.1464")+sign*height
        price = Q(".0185")-Q(".01752")*sign*height
        rho = (-Q("1.2")*ray, Q("1e-11"))[i]
        nu = (-j-Q(".00090"), j+Q(".000004")+3*ray-Q(".00037"))[i]
        D = Q(".08")*(d-z-means[i])-alphas[i]*force-rho
        C = Q(".04")*d*(d-2*z)+etas[i]*risk+nu-price
        assert sign*D*10**6 > margin and -sign*C*10**6 > margin
        if sign < 0:
            assert Q(".08")*(d-z)-6*etas[i]*fmax/7 > Q(".08")
        print(name, "lower" if i == 0 else "upper",
              "force and price margins above", int(sign*D*10**6),
              int(-sign*C*10**6), "millionths")


def check_fifth(f, gd, gl):
    """Use the occupation value and derivatives of its logarithm."""
    F, E = -f*gd, f*(1-gl)
    assert 0 < f < arb(".146")
    assert arb(".255049") < F < arb(".255051")
    assert arb(".090162") < E < arb(".090164")
    print("Occupation at (8.07,9.025), f F E", f.str(12), F.str(12), E.str(12))
    derivative_bounds("8.054 8.094 8.9795 9.0715", ".36 .371", "1.54 1.64 .338 .371")
    bracket("Initial", *row("8.054 8.094 .013 .046 .0017 .000035"),
            row(".745 .751"), row(".999 1.008"), row(".999 1.008"), 300)
    dminus, dplus = row("8.0707 8.0770")
    bracket("Refined", dminus, dplus, *row(".004 .0075 .0013 .000015"),
            row(".7476 .7478"), row("1.0023 1.0048"), row("1.0019 1.0041"), 10)
    # The two opposite corners bound the physical risk by monotonicity.
    emin = line(dplus, Q("9.018"))[2]
    emax = line(dminus, Q("9.033"))[3]
    lower = Q("1.0019")*emin-Q("1e-11")
    upper = Q("1.0041")*emax+Q(".000004")+3*Q(".000015")+Q("1e-11")
    assert Q(".08880") < lower < upper < Q(".09084")
    print("Risk at the measured fifth mean between", float(lower), "and", float(upper))
    # The tighter upper spacing still gives the stated localization windows.
    assert Q("8.070") < dminus < dplus < Q("8.0773")
    assert Q("35.8947") == Q("27.824")+dminus and Q("27.828")+dplus == Q("35.905")
    assert Q("3.92") < dminus-Q("4.1504") and dplus-Q("4.1424") < Q("3.935")
    print("PASS both switch comparisons and the fifth risk from the occupation point")


def source_bounds():
    # Truncate the Gaussian recurrence for m at the second and third levels.
    def lower(x):
        return 25/(x+50/x)

    def upper(x):
        return 25/(x+50/(x+75/x))

    def log_ratio(a, b):
        t = (a-b)/(a+b)
        assert 0 < t < 1
        bottom = 2*(t+t**3/3)
        return bottom, bottom+2*t**5/(5*(1-t*t))

    x, y, z, w = row("31.979 40.3597 31.966 40.385")
    assert upper(x) < Q(".748") and lower(y) > Q(".6009")
    assert lower(z) > Q(".745") and upper(w) < Q(".6015")
    # M=q(T)-q(R). The bounds q(R)/M<.000009 and r_6<.0000014 are inputs.
    lo = (y*y-x*x)/50 + log_ratio(y+Q(".6009"), x+Q(".748"))[0] - Q(".000009")
    hi = (w*w-z*z)/50 + log_ratio(w+Q(".6015"), z+Q(".745"))[1] + Q(".0000014")
    assert lo > Q("12.3493") and hi < Q("12.408")


def check_sixth(f, gd, gl):
    """Both tests at R with the unchanged inward price estimates."""
    F, E = -f*gd, f*(1-gl)
    assert arb(".163384") < f < arb(".163386")
    assert arb(".303783") < F < arb(".303785")
    assert arb(".105625") < E < arb(".105627")
    print("Occupation at (8.70,12.47), f F E", f.str(12), F.str(12), E.str(12))
    source_bounds()
    derivative_bounds("8.70 8.72 12.3493 12.47", ".335 .346", "1.64 1.74 .31 .35")
    d, D, h, H = row("8.70 8.72 .1207 .062")
    assert Q("12.47")-h == Q("12.3493") and Q("12.47")-H == Q("12.408")
    assert Q("44.5947")-Q("35.8947") == d and Q("44.625")-Q("35.905") == D
    assert Q("40.3597")-Q("35.8947") == Q("4.465")
    assert Q("40.385")-Q("35.905") == Q("4.48")
    # Lower test: only L decreases. Bound exp(-u) below by its cubic.
    u = Q(".35")*h
    flo = Q(".303783")*(1-u+u*u/2-u**3/6)
    elo = Q(".105625")-h*(Q(".303785")+2*Q(".163386")/d)/d
    fmax = Q(".303785")/(1+Q(".31")*h)
    assert Q(".08")*(d-Q("4.465"))-6*Q(".9978")*fmax/7 > Q(".08")
    # Upper test: use exp(v) >= 1+v+v^2/2 and integrate the lower
    # tangents to the exponential to bound the averages of F and f.
    v = Q("1.64")*(D-d)+Q(".31")*H
    fhi = Q(".303785")/(1+v+v*v/2)
    assert Q(".303783")*(1-(Q("1.74")*(D-d)+Q(".35")*H)/2) > Q(".2952")
    assert Q(".163384")*(1-(D*(D-d)/4+H/2)/2) > Q(".1572")
    ehi = Q(".105627")-Q(".65")*(D-d)*Q(".2952")-H*(Q(".2952")+2*Q(".1572")/D)/D
    assert flo > Q(".291216") and elo > Q(".100889")
    assert fhi < Q(".288393") and ehi < Q(".099435")
    for sign, spacing, force, risk, data, target in [
        (-1, d, flo, elo, "4.465 .6009 .9985 .9978 -.0000017 -.00061 .01988", (50, 137)),
        (1, D, fhi, ehi, "4.48 .6015 1.009 1.0072 1e-11 .000009 .0165", (91, 52)),
    ]:
        z, m, alpha, eta, rho, nu, price = row(data)
        residual = Q(".08")*(spacing-z-m)-alpha*force-rho
        cost = Q(".04")*spacing*(spacing-2*z)+eta*risk+nu-price
        assert sign*residual*10**6 > target[0] and -sign*cost*10**6 > target[1]
        print("Sixth", "lower" if sign < 0 else "upper",
              "force and price margins above", *target, "millionths")
    print("PASS the sixth comparison from the occupation point")


if __name__ == "__main__":
    from pathlib import Path
    import sys
    from flint import ctx
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"methods"))
    from Binary import moments
    ctx.prec = 240
    check_fifth(*moments(arb("8.07"), arb("9.025"))[:3])
    check_sixth(*moments(arb("8.70"), arb("12.47"))[:3])
