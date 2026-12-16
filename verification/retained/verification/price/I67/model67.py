"""Exact thirteen-piece trial with stationary outer cutoffs."""
from flint import arb as A,arb_poly as P,fmpq as Q,fmpq_poly as R,ctx
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from math import comb
import os,json
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
home=Path(__file__).resolve().parent
def data(s,h):
    z=(home/'data'/s).read_bytes()
    assert sha256(z).hexdigest()==h
    return json.loads(z)
base=data('base.json','0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41')
motion=data('motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
def rat(x):
    r=Fraction(x)
    return Q(r.numerator,r.denominator)
def legendre(d=18):
    u=R([0,1])
    return [sum((comb(k,i)**2*(u-1)**(k-i)*(u+1)**i for i in range(k+1)),R([]))/2**k for k in range(d+1)]
def full():
    cuts=[R([rat(c),rat(motion['cuts'][min(abs(i-9),abs(i-10),8)])]) for i,c in enumerate(base['cuts'])]
    coeff=[]
    for j,row in enumerate(base['pieces']):
        C=list(map(rat,row['coefficients']))
        V=list(map(rat,motion['cs'][min(abs(j-9),7)]))
        assert 19==len(C)>=len(V)
        V+=[Q(0)]*(len(C)-len(V))
        coeff.append([R([u,v*(-1 if j<9 and i%2 else 1)]) for i,(u,v) in enumerate(zip(C,V))])
    return cuts,coeff
def model(endpoint='48.78'):
    X,C=full()
    X=X[3:17];C=C[3:16]
    L=legendre()
    for i,s in [(0,-1),(12,1)]:
        a=R([X[i][0]+X[i+1][0],X[i+1][0]-X[i][0]])
        X[0 if i==0 else -1]=R([s*rat(endpoint)])
        v=R([X[i][0]+X[i+1][0],X[i+1][0]-X[i][0]])
        u=(v-a[0])/a[1]
        # Affine restriction at b=0. The velocities may be specified independently.
        new=sum((z[0]*p(u) for p,z in zip(L,C[i])),R([]))
        for j in reversed(range(19)):
            w=new[j]/L[j][j]
            new-=L[j]*w
            C[i][j]=R([w,C[i][j][1]])
        assert not new
    rev=R([0,-1])
    for x,y in zip(X,X[::-1]):assert x==-y(rev)
    for u,v in zip(C,C[::-1]):
        for i,x in enumerate(u):assert x==(-1)**(i+1)*v[i](rev)
    return X,C
