from fractions import Fraction as F
from pathlib import Path
import json
assert __debug__, "Run without -O"
z=json.load(open(Path(__file__).resolve().parent.parent/'proof/Ordinary-lower/match/trial.json'))[-1]
r,s=map(F,(z['r'],z['speed']))
assert s>0 and r-F('.060')*s>F('39.50')
assert r<F('40.371664') and r+F('.060')*s<F('40.451716')
# Machin's identity, 1/sqrt(2*pi) enclosed to 60 places.
def atan(d,n):
    return sum(F((-1)**j,d**(2*j+1)*(2*j+1)) for j in range(n+1))
L=16*atan(5,51)-4*atan(239,18)
U=16*atan(5,52)-4*atan(239,17)
lo=F('.398942280401432677939946059934381868475858631164934657665925')
hi=lo+F(1,10**60)
assert 2*U*lo**2<1<2*L*hi**2
# Return survival and density bounds by Taylor remainder signs at 319 and 320.
def values(x):
    t=-x*x/50
    assert 0<x<=53
    terms=[F(1)]
    for k in range(1,321): terms.append(terms[-1]*t/k)
    pU=sum(terms)
    pL=pU-terms[-1]
    fU=sum(v/(2*j+1) for j,v in enumerate(terms))
    fL=fU-terms[-1]/641
    assert 0<pL<pU and 0<fL<fU
    return F(1,2)-hi*x*fU/5,F(1,2)-lo*x*fL/5,lo*pL/5,hi*pU/5
t=F('39.5')
qL,qU,gL,gU=values(t)
M=25*gU-t*qL
assert M>0
def debit(W):
    qL,qU,gL,gU=values(W)
    m=M-(25*gL-t*qU)
    assert m>0 and qL>0
    return F('.16')*M*m/qL
res=debit(F('40.371664'))+debit(F('40.451716'))
print('Continuation upper',float(res))
assert 0<res<F('3.257786e-16')<F('3.26e-16')
