"""Integer inputs to the ordered graph, using Gaussian moments for binary overlaps."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
from hashlib import sha256
if not __debug__:
    raise RuntimeError('Enable assertions')
D=10**70
P,Q,L=1562500000,640000000,10**9
def ceil(n,d):return -(-n//d)
def atan(n):
    lo=sum(F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(54))
    return lo,lo+F(1,109*n**109)
a,b=atan(5)
c,d=atan(239)
low,high=32*a-8*d,32*b-8*c
al=isqrt(low*D*D//1)
ah=isqrt(high*D*D//1)+1
assert al*al<low*D*D<high*D*D<ah*ah
def floor(l,h,m=D):
    assert l<=h and h//m==l//m
    return l//m
# All abscissae use denominator 10000. Positive terms only, truncation enclosed.
@lru_cache(None)
def series(z,odd=False):
    assert 0<=z<=95000
    t=u=v=w=D
    k=z*z
    for j in range(1,221):
        g=10**8*(2*j+int(odd))
        t=t*k//g
        u=ceil(u*k,g)
        v+=t
        w+=u
    # Every later ratio is at most 9.5^2/442 < 1/4.
    return v,w+u
@lru_cache(None)
def phi(z):
    l,h=series(abs(z))
    return D**3//(h*ah),ceil(D**3,l*al)
@lru_cache(None)
def area(z):
    if z<0:
        v,w=area(-z)
        return -w,-v
    f,g=phi(z)
    l,h=series(z,True)
    return f*z*l//(10000*D),ceil(g*z*h,10000*D)
def seg(l,h):
    a,b=area(l);c,d=area(h)
    return c-b,d-a
def half(i,s):
    if i+s>1600:return (0,0)
    x,y=i*25,(i+s)*25
    l,h=seg(min(x,y),max(x,y))
    f,g=phi(x);u,v=phi(y)
    return min(l*(1+s*i),h*(1+s*i))+400*(u-g),max(l*(1+s*i),h*(1+s*i))+400*(v-f)
def hat(i):
    a,b=half(i,-1);c,d=half(i,1)
    return floor((a+c)*P,(b+d)*P)
def scaled(x,s=1,t=1):return floor(x[0]*s,x[1]*s,D*t)
def knots():
    A=[*range(13),14,16,20,24]
    C=[22,26,30,34,40,44,48,52,54,56,58,60,62,64,68]
    yield [hat(i) for i in range(1601)]
    yield [scaled(phi(25*i),P,400) for i in range(1601)]
    for code in (A,C):
        for j in code:
            def wt(i):
                r=7000-75*j+3*i//10 if code==A else min(4168,5968-80*j)
                return scaled(seg(i*100-r,i*100+r),L)
            yield [wt(i) for i in range(481)]
    for j in A:
        # First mesh with independent derivative bisection, direct integer tangent.
        b=10195+150*j
        M=1<<20
        def bound(t):
            def diff(i):return 10*t*M**3-2*b*i*M**2+92000*i**3
            i,h=0,M//4
            while h-i>1:
                m=(h+i)//2
                if diff(m)>0:i=m
                else:h=m
            assert diff(i)>=0 and (h==M//4 or diff(h)<=0)
            p=i*(10*t*M**3-i*(b*M**2-23000*i*i))
            return ceil(64000*(p+diff(i)),M**4)
        yield [bound(i) for i in range(433)]
    for k in range(71,181):
        l,h=F(k-1,20),F(k+1,20)
        s=h/4-2/h
        c=max(0,s*s-2/(h*h)-F(1,4))
        u,v=series((k-1)*250) # exp(l^2/8)
        def rate(r):
            x=l*L*r/6400
            a,b=x*al/v,x*ah/u
            assert -(-a//1)==-(-b//1)
            return -(-a//1)
        row=[rate(c+F(61,100)*s+F(185,1000)),rate(2*s+F(61,100))]
        row.extend(credits(k) if k<180 else [0]*73)
        yield row
def ratio(j):
    return R((8+j%8)*2**(j//8))/8

# Symmetry turns the binary price divided by 1+r into a Stieltjes transform
# of the variable p(r)=(1+r)^2/r. Interpolate D(p)^2 times this transform.
def coefficients():
    from math import prod
    p=lambda r:(1+r)**2/r
    s=[p(r) for r in ratios]
    def D(x):return prod(x.sqrt()+z.sqrt() for z in s)
    def N(x):return prod(x.sqrt()-z.sqrt() for z in s)
    C=[D(y)**2/(1+r)/prod(y-z for k,z in enumerate(s) if i!=k)
       for i,(r,y) in enumerate(zip(ratios,s,strict=True))]
    for j in range(73):
        r=ratio(j)
        if r in ratios:
            yield [R(int(z==r)) for z in ratios]
            continue
        x=p(r)
        f=(1+r)/(D(x)+abs(N(x)))**2
        row=[f*c*prod(x-z for k,z in enumerate(s) if i!=k)
             for i,c in enumerate(C)]
        # The overlap routine uses h+1. Use h-1 at negative weights.
        yield [w.min(w*den/(den-2)) for w in row]


def credits(k):
    # x is measured from the left signal, in units of 1/80.
    thresholds=(178,202,218,234,242)
    def pct(i):
        return [10,45,85,97,99,100][sum(abs(i)>2*t for t in thresholds)]
    lo,hi=-400+2*k,400+2*k
    edges=sorted({lo,hi}|{u for c in (0,4*k) for t in thresholds for u in (c-t,c+t) if lo<u<hi})
    bands=[(R(i)/80,R(h)/80,pct(i+h),pct(i+h-8*k)) for i,h in zip(edges,edges[1:])]
    d=R(k)/20
    nodes=[sum(overlap(d,x,y,r*a/100,R(b)/100) for x,y,a,b in bands) for r in ratios]
    last=0
    for row in weights:
        v=sum(w*f for w,f in zip(row,nodes,strict=True))
        z=int((v*L).floor().unique_fmpz())
        assert z>0
        # Monotonicity of the exact price preserves all earlier lower bounds.
        last=max(last,z)
        yield last
from flint import arb as R,ctx
from binary_overlap import overlap,den
ctx.prec=192
ratios=[R(2)**j for j in (0, 1, 2, 3, 5, 9)]
weights=list(coefficients())
raw=''.join(' '.join(map(str,t))+'\n' for t in knots()).encode()
digest=sha256(raw).hexdigest()
print('Ordered graph table',len(raw.split()),digest)
assert len(raw.split())==34205
assert digest=='7e6b3b6f46af79f92cf9482d8adf5c738ba0634b6b79531f60d56519b2abbba0'
print('PASS full integer input regeneration')
