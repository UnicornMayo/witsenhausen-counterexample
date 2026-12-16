"""Scalar implications for the measured groups. Inputs are conditional inequalities."""
from fractions import Fraction
from pathlib import Path
import json
import os
from flint import arb, ctx

if not __debug__ or "WITS_SHARED_SLOT_FD" not in os.environ:
    raise RuntimeError("Run the replay driver with assertions enabled.")
ctx.prec = 256
A = arb

def q(x):
    return (x/A(50).sqrt()).erfc()/2

def odds(entry, end):
    return q(end)/(q(entry)-q(end))

# Keep the lower intercept before its final downward rounding.
budget = (Fraction(".166922310095540647682618268095951")
          - Fraction(".16692231009554017380") + Fraction("3.303e-16"))
assert budget == Fraction("8.04182618268095951e-16") < Fraction(".9")**2/10**15
h = A("1.31")
ell_error = A(".0009")+h*A(".00688")+A(".000015")
assert ell_error < A(".010")
assert A("9.02546627")-ell_error-A(".000035") > A("9.0149")
assert A("9.02546627")+ell_error < A("9.0360")

# The fifth measurement may be censored. Use its original, coarse data here.
Q = A("31.97209689073855")
v_min = Q-A("4.14635629")-A(".00183")+A("8.054")
n_gap = A(".0177")*(A("8.054")-A("4.172")-A(".0313"))-A(".0313")
assert n_gap > A(".036")
assert odds(Q+A(".02285"), v_min+A(".036")+A("3.75")) < A(".000015")

# Before H71 the only lower bound used for the far trace is 7.87.
assert A("8.070")-A(".24")-A(".0313") > A("7.07")
assert A("7.87")-A(".65") > A("7.07")
gain = Fraction(".65")*Fraction(".000035")
assert gain == Fraction(".00002275")
assert Fraction("4.20")-gain > Fraction("4.19997")
assert Fraction("7.87")-gain > Fraction("7.86")
assert Fraction(".00148")/Fraction(".155") > Fraction(".00954")
assert Fraction("9.439")+gain < Fraction("9.44")
assert Fraction("9.44")-Fraction("7.87") == Fraction("1.57")

# The post-attachment bounds allow the improved tail bound only after
# the coarse slope has excluded a far contact through radius 4.15.
assert A(".047")*A("5.10") < A(".240")
assert A(".047")*A("4.40") < A(".207")
assert odds(A("43.98")-A("3.46"), A("43.98")+A("4.15")) < A("1.4e-6")
assert A(".047")*A("9.50") < A(".46")
assert A(".03854")*25/A("40.09") < A(".0241")

# Both relative mass bounds use the same Gaussian modulus in checks/nested.py.
# The measured wings cover the whole retained source interval.
w0,w1 = A("44.5947"),A("44.625023")
r0,r1 = A("40.359"),A("40.386")
nlo = A(".0176")*(w0-A(".0241")-r1)-A(".0241")
nhi = A(".03854")*(w1-r0)/(1-A(".03854"))
assert nlo>0 and nhi<A(".172") and nhi+A("4.40")<A("4.794")
assert w0+nlo+A("4.15")>A("48.79424")
assert odds(r1,A("48.79424")) < A("2.56e-7")

print("PASS projection, occupation and sixth contact inputs", ell_error, nlo, nhi)
