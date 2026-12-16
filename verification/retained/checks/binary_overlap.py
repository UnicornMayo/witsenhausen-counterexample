"""Gaussian comparisons on any interval by polynomial approximation of 1/(1+q)."""
from flint import arb as R
assert __debug__

def tail(x):
    return (x/R(2).sqrt()).erfc()/2
def interval(l,r):
    return tail(l)-tail(r) if l>=0 else tail(-r)-tail(-l)

# Integer coefficients of (T8(3)-T8(1-2q))/(1+q).
def coeff():
    p=[1,-2]
    for _ in range(3):
        k=[0]*(2*len(p)-1)
        for i,u in enumerate(p):
            for j,v in enumerate(p):
                k[i+j]+=2*u*v
        k[0]-=1
        p=k
    h=sum(v*(-1)**i for i,v in enumerate(p))
    assert h==665857
    out=[h-p[0]]
    for v in p[1:-1]:
        out.append(-v-out[-1])
    assert out[-1]==-p[-1] and len(out)==8
    return out,h+1
coef,den=coeff()

def overlap(d,x,y,a,b):
    # The two weighted signals have densities a phi(s), b phi(s-d).
    assert d>0 and a>0 and b>0 and x<y
    w=a/b
    z=d/2+w.log()/d
    p=z.max(x).min(y)
    v=R(0)
    for k,c in enumerate(coef):
        m=R(0)
        if not z<=x:m+=interval(x-(k+1)*d,p-(k+1)*d)/w**k
        if not z>=y:m+=interval(p+k*d,y+k*d)*w**(k+1)
        v+=c*(k*(k+1)*d*d/2).exp()*m
    assert v>0,(v,d,x,y,a,b,z)
    return d*d*b*v/den
