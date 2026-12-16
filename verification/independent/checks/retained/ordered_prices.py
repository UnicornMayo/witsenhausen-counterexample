"""Direct audit of all masked prices in retained/Entry.tex, §2.
Requires ordered.dat from the instructions in ordered.cpp. Run with Python 3.12, python-flint 0.9.0.
"""
from pathlib import Path
from flint import acb as C, arb as A, ctx
from hashlib import sha256
import sys
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=76
raw=Path(sys.argv[1] if len(sys.argv)>1 else "ordered.dat").read_bytes()
assert sha256(raw).hexdigest()=="7e6b3b6f46af79f92cf9482d8adf5c738ba0634b6b79531f60d56519b2abbba0"
table=[list(map(int,row.split())) for row in raw.splitlines()[-110:]]
norm=1/(2*A.pi()).sqrt()
thresholds=[178,202,218,234,242]
def mask(x):
    return A([10,45,85,97,99,100][sum(abs(x)>2*b for b in thresholds)])/100

def exact(j,k):
    # Integrate the harmonic mean of the actual piecewise Gaussian likelihoods.
    d=A(j)/20
    ratio=A(2)**(k//8)*(8+k%8)/8
    cut={-400,400}
    for c in (-2*j,2*j):
        for b in thresholds:
            cut.update(t for t in (c-b,c+b) if abs(t)<400)
    cut=sorted(cut)
    total=0
    for l,r in zip(cut,cut[1:]):
        a=ratio*mask(l+r+4*j)
        b=mask(l+r-4*j)
        def reciprocal(y,analytic):
            return norm*d*d/(((y+d/2)**2/2).exp()/a+((y-d/2)**2/2).exp()/b)
        total+=C.integral(reciprocal,A(l)/80,A(r)/80).real
    return total

for j in range(71,180):
    slacks=[]
    for k in range(73):
        tested=A(table[j-71][2+k])/10**9
        val=exact(j,k)
        assert val>tested
        slacks.append((val-tested).lower())
    print("Spacing index",j,"minimum slack over 73 ratios",min(slacks).str(11),flush=True)
