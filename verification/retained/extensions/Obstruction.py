"""Exact scalar checks for the two analytic obstruction examples. No parameter search."""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("assertions required")

def row(s):
    return list(map(Q,s.split()))

# x*I_(2j), I_(2j+1) as affine functions of h=x*I0, x^2=z.
def bounds(z):
    seq=[(Q(0),Q(1)),(Q(1),Q(-1))]
    for k in range(1,9):
        seq.append(tuple(k*u-(z if k%2 else 1)*v for u,v in zip(seq[-2],seq[-1])))
    assert seq[8][1]>0>seq[9][1]
    return tuple(-2-4*b/m for b,m in seq[8:10])

for z,lo,hi in [row("1.5 .84 1"),row("2 1.02 1.04"),row("3 1.23 1.242")]:
    l,r=bounds(z)
    assert lo<l<r<hi
    print("z and supporting C bounds",z,l,r)
def tangent(C,z):
    return (1+z)*(C+2)/(2*z)-2
assert tangent(Q("1.02"),2)>Q(".17")>tangent(Q("1.242"),3)
assert tangent(Q(".84"),Q("1.5"))>Q(".36")>tangent(Q("1.04"),2)
assert Q("1.242")-tangent(Q("1.242"),3)-Q(".51")<Q(".571")
assert Q("1.04")-tangent(Q("1.04"),2)/2-Q(".90")==0

def cosine(s):
    u=sum((-1)**k*s**(2*k)/factorial(2*k) for k in range(7))
    return u-s**14/factorial(14),u
def sine(s):
    u=sum((-1)**k*s**(2*k+1)/factorial(2*k+1) for k in range(7))
    return u-s**15/factorial(15),u

# For 0<=s<=7 the cubic minorant of cos(sqrt(s))+alpha*s attains
# its minimum at 10-sqrt(240*alpha-20). Use rational square-root brackets.
def minorant(alpha,c):
    v=240*alpha-20
    k=isqrt(v.numerator*10**12//v.denominator)
    l=10-Q(k+1,10**6)
    h=10-Q(k,10**6)
    assert 0<l<h<7 and (10-h)**2<=v<(10-l)**2
    assert 1+(alpha-Q(".5"))*h+l**2/24-h**3/720>c
    assert c-7*alpha<-1

# The Gaussian tail correction contributes <=1e-5 to curvature through y
# and >100 from y+.004 onward, directly from a tail likelihood ratio.
assert Q(".004")*(5001-Q(".59"))-Q(".004")**2/2 > 20
assert Q("1e-5")*sum(Q(20)**k/factorial(k) for k in range(21))/2 > 100
a,p,w = row(".04 .17 3.5")
for b,y,alpha,c,V,D in [row(".021 .59 .25 .56 .2705 .301"),row(".024 .575 .22 .45 .2703 .30595")]:
    minorant(alpha,c)
    k=(w*w-3)*b
    assert Q(".4")-b*w*w>0
    assert Q(".4")+3*(p+b)+k*c > Q("1.081")
    assert Q(".60")-k*alpha*w*w>0
    lower=p+Q(".2")*y*y+b*(1-cosine(w*y)[1])
    upper=Q(".4")*y+w*b*sine(w*y)[1]+Q("1e-5")*y
    assert lower>V>Q(".27")
    assert upper<D<2*a*(Q("4.4")-y)
    gap=(1-Q(".7")*y*y)*V-(1+Q("1.4")*y*y)*p+y*y*(Q(".625")+Q(".115")*y*y)-y*D
    assert gap>Q(".002")
    print("contact, risk lower, derivative upper, G2 deficit lower",y,V,D,Q(".002"))
    if y==Q(".575"):
        assert upper-Q("1e-5")*y<Q(".30594")
        t=Q(".58")
        assert Q(".4")+b*w*sine(w*t)[0]/t > Q(".529")
        assert t-y-Q(".004")>=Q(".001")
        assert Q(".529")*t+Q(".001")*100 > max(Q(".31"),Q(".528")*Q(".59"))

# F dominates the entire risk profile of the single linear report .26*x.
t=Q(".60")
assert cosine(w*t)[1]<Q("-.5")
assert Q(".2")-Q(".74")**2+Q(".021")*w*w/2<0
assert p+Q(".2")*t*t+Q(".021")*Q("1.5")>Q(".26")**2+Q(".74")**2*t*t
assert Q(".4")*t+100*(t-Q(".594")) > 2*Q(".74")**2*t
print("PASS every scalar D envelope, contact obstruction, derivative-only obstruction, all nonnegative risk comparisons")
