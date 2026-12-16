"""Directed scalar checks for proving R0 = R from the first switch only.

Requires python-flint and the local Binary.py and binary_overlap.py.
The occupation prices, first switch and measured branch data are inputs.
"""
from pathlib import Path
import sys
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("The assertions are part of this check.")

archive = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(archive / "verification" / "methods"))
from Binary import binary

ctx.prec = 192

def row(s):
    return tuple(A(x) for x in s.split())

def q(x):
    return (x / A(50).sqrt()).erfc() / 2

def mean(x):
    return 5 * (-x*x/50).exp() / ((2*A.pi()).sqrt()*q(x)) - x

def odds(x, h):
    return (q(x)/q(x+h)-1).log()

def show(label, *values):
    print(label, *(v.str(11) for v in values))

a, c, eps = row(".04 .08 1e-11")
assert A("31.5")+eps < A("31.66")
fixed = A(".27") * q(A("27.72")-eps) / A("6e-7")
assert fixed < A(".00675")
show("Fourth fixed point correction", fixed)

dlo, dhi, zlo, zhi = row("8.054 8.094 4.1334 4.1594")
assert 41464 - 130 == 41334 and 41464 + 130 == 41594
tlo, thi = row("31.883 32.06")
assert tlo < A("27.75")+zlo and A("27.90")+zhi < thi
assert A(".745") < mean(thi) < mean(tlo) < A(".751")
assert A("1.26") < A("31.66")/25 and A("32.52")/25+1/A("31.66") < A("1.34")
L, err, rmax = row("9.0255 .028 .000035")
qlo, qhi = row("8.9795 9.0715")
assert qlo < L-err-A("1.34")*A(".013")
assert qhi > L+err+A("1.34")*A(".013")+rmax
assert L-err+A("1.26")*A(".013") > A("9.0138")
assert L+err+rmax-A("1.26")*A(".013") < A("9.0372")
assert A("1.34") < 2*dlo/7 and 0 < qlo < qhi < dlo*dlo/4
assert dlo-A(".24") > A("7.80")
assert A(".03866")*25/A("31.66") < A(".0313")
assert A(".03866")*A("8.65") < A(".34")
assert A(".546")*A(".03866")**2 < A(".000817")
assert 9*(A(".03866")*25/A("31.66"))**4 < A(".000009")

# A lower confrontation is optional for R0 = R. It serves for later odds.
ulo, uhi = row("3.911 3.947")
fminus = binary(zhi+ulo, A("9.0138"))[0]
fplus = binary(zlo+uhi, A("9.0372"))[0]
lower = c*(ulo-A(".745"))-A(".999")*fminus+A("1.2")*rmax
upper = c*(uhi-A(".751"))-A("1.008")*fplus-A("1e-11")
assert lower < A("-.00027") and upper > A(".00166")
show("Force residual upper at the lower test and lower at the upper test", lower, upper)

elow = A(".999")*binary(dhi,qlo)[1]-A("1e-11")
ehigh = A("1.008")*binary(dlo,qhi)[1]+A(".000004")+3*rmax+A("1e-11")
assert elow > A(".084") and ehigh < A(".096")
show("Full risk bounds at the measured fifth mean", elow, ehigh)

# Consequence of the same two prices and the physical force.
# E/F increases in log odds and decreases in spacing.
ff, ee = binary(dlo, qhi)
upper_ratio = A("1.008")*(ee/ff)*(c*(uhi-A(".745"))+A("1.2")*rmax)/A(".999")
upper_ratio += A(".000004")+3*rmax+A("1e-11")
assert upper_ratio < A(".092")
show("Upper risk by the price to force ratio", upper_ratio)

j, s, sigma = row("4.70 4.66 .62")
assert A("4.65")+A(".056") > j and A("8.65")-uhi > j
env = A(".084")+a*(j*j-A(".03866")*((A("8.65")-A(".73"))**2+A(".546")))
assert env-a*s*s > A(".00113")
show("Endpoint lower bound and excess over a s squared", env, env-a*s*s)
assert 388 + 470 == 858
lo, hi = odds(tlo, A("8.58")), odds(thi, A("8.65"))
assert A("12.47")-A(".56") < A("12.636") < lo < hi < A("12.827") < A("12.47")+A(".56")
assert q(thi)-q(A("38.81")) > A("6.5e-11")
assert 25/(tlo+A("8.58")) < sigma
assert A("8.70")+A(".19")*(hi-A("12.47"))-j < A("4.07")
assert A("8.70")+A(".19")*(lo-A("12.47"))-(A("8.65")-A("3.88")) > sigma
show("Log odds at an alleged long endpoint", lo, hi)
b = A("4.07")
gain = a*((s-b)*(s+b-2*sigma)-2*sigma**2*(-s/sigma).exp())-A(".165")
assert gain > A(".011")
show("Saving per unit suffix mass", gain)
print("PASS conditional fifth departure before the eleven-group comparison")
