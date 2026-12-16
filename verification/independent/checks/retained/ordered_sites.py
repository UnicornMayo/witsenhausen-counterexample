"""Check the remaining ordering table entries via exact rational arithmetic and Gaussian cdfs.
Requires ordered.dat generated as in ordered.cpp, Python 3.12, and python-flint 0.9.0.
"""
from pathlib import Path
from flint import arb as A, ctx
from hashlib import sha256
import sys
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=144
raw=Path(sys.argv[1] if len(sys.argv)>1 else "ordered.dat").read_bytes()
assert sha256(raw).hexdigest()=="7e6b3b6f46af79f92cf9482d8adf5c738ba0634b6b79531f60d56519b2abbba0"
hat,pdf,*rows=[list(map(int,row.split())) for row in raw.splitlines()]
P,Q=1562500000,640000000
def phi(z): return (-(z*z)/2).exp()/(2*A.pi()).sqrt()
def cdf(z): return (z/A(2).sqrt()).erf()/2
for i in range(1601):
    z=A(i)/400
    mass=0
    for s in [-1,1]:
        if i+s<=1600:
            x=A(i+s)/400
            mass+=(1+s*i)*s*(cdf(x)-cdf(z))+400*(phi(x)-phi(z))
    assert hat[i]==int((P*mass).floor().unique_fmpz())
    assert pdf[i]==int((P*phi(z)/400).floor().unique_fmpz())
print("3202 hat and density entries checked")
labels=[*range(13),14,16,20,24,22,26,30,34,40,44,48,52,54,56,58,60,62,64,68]
for n,j in enumerate(labels):
    for i,val in enumerate(rows[n]):
        r=7000-75*j+(3*i)//10 if n<17 else min(4168,5968-80*j)
        mass=cdf(A(i*100+r)/10000)-cdf(A(i*100-r)/10000)
        assert int((10**9*mass).floor().unique_fmpz())==val
print("15392 vertex weights checked")
for n,j in enumerate(labels[:17]):
    for t,val in enumerate(rows[n+32]):
        # The quartic is concave on [0,1/4]. Bisect on a finer grid
        # and use an upper tangent bound on the enclosing interval.
        b=10195+150*j
        H=1<<48
        def grad(u):return 10*t*H**3-2*b*u*H**2+92000*u**3
        low,high=0,H//4
        if grad(high)>=0:low=high
        else:
            while high-low>1:
                m=(low+high)//2
                if grad(m)>0:low=m
                else:high=m
        z=low
        top=10*t*z*H**3-b*z*z*H**2+23000*z**4+grad(z)*(high-low)
        assert Q*top<=val*10000*H**4
print("7361 site loss upper bounds checked")
for j in range(71,181):
    lo,hi=A(j-1)/20,A(j+1)/20
    s=hi/4-2/hi
    c=A(0).max(s*s-2/hi**2-A(1)/4)
    common=10**9*lo*(-lo**2/8).exp()*(A.pi()/2).sqrt()/3200
    for k,coeff in enumerate([c+A('.61')*s+A('.185'),2*s+A('.61')]):
        assert rows[j-71+49][k]>=common*coeff
assert rows[-1][2:]==[0]*73
print("220 curvature debits and 73 omitted credits checked")
