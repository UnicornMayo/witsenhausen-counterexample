"""Proof primitives. Python integer endpoints on a 10^-84 lattice. No floating point.
Run via ledger.py or pressure.py in the shared solver slot. Exact decimal inputs only.
"""
from fractions import Fraction
from math import isqrt
from functools import lru_cache
import os
if not __debug__ or 'WITS_SHARED_SLOT_FD' not in os.environ:
    raise RuntimeError("requires scientific supervisor and assertions")
places=84
one=10**places

def scaled(i):
    assert type(i) is int
    f=("%0*d"%(places+1,abs(i)))
    return ("-" if i<0 else "")+f[:-places]+"."+f[-places:]

class I:
    __slots__=("l","h")
    def __init__(self,l,h):
        assert type(l) is type(h) is int and l<=h
        self.l=l
        self.h=h
    def __repr__(self):return '['+scaled(self.l)+', '+scaled(self.h)+']'
    def low(self):return I(self.l,self.l)
    def high(self):return I(self.h,self.h)
    def __add__(self,y):
        y=R(y)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,y):return self+-R(y)
    def __rsub__(self,y):return R(y)+-self
    def __mul__(self,y):
        if type(y) is int:
            return I(self.l*y,self.h*y) if y>=0 else I(self.h*y,self.l*y)
        y=R(y)
        m=(self.l*y.l,self.l*y.h,self.h*y.l,self.h*y.h)
        return I(min(m)//one,-(-max(m)//one))
    __rmul__=__mul__
    def inv(self):
        assert self.l*self.h>0
        return I(one*one//self.h,-((-one*one)//self.l))
    def __truediv__(self,y):
        if type(y) is int and y>0:return I(self.l//y,-(-self.h//y))
        return self*R(y).inv()
    def __rtruediv__(self,y):return R(y)*self.inv()
    def __pow__(self,n):
        assert type(n) is int and n>=0
        t=R(1)
        for _ in range(n):t=t*self
        return t
    def __lt__(self,y):return self.h<R(y).l
    def __le__(self,y):return self.h<=R(y).l
    def __gt__(self,y):return R(y).h<self.l
    def __ge__(self,y):return R(y).h<=self.l
    def __abs__(self):
        return I(self.l if self.l>0 else max(0,-self.h),max(-self.l,self.h))

def R(x):
    if isinstance(x,I):return x
    assert type(x) in (str,int,Fraction)
    x=Fraction(x)*one
    return I(x.numerator//x.denominator,-(-x.numerator//x.denominator))
def row(s):return tuple(map(R,s.split()))
def hull(l,h):return I(R(l).l,R(h).h)
def bigger(l,h):return I(max(R(l).l,R(h).l),max(R(l).h,R(h).h))
def sqrt(x):
    x=R(x)
    return I(isqrt(x.l*one),isqrt(x.h*one)+1)

def atan_inv(n):
    z=R(1)/n
    a=z
    v=a
    for k in range(1,68):
        a=-a*z*z
        v+=a/(2*k+1)
    return hull(v,v-a*z*z/137)
pi=16*atan_inv(5)-4*atan_inv(239)
phi0=1/sqrt(2*pi)
assert R('3.14159')<pi<R('3.14160')
assert R('.39894')<phi0<R('.39895')

@lru_cache(None)
def exponential(k):
    if k==0:return R(1)
    t=I(abs(k),abs(k))/256
    assert t<=1
    u=R(1)
    w=u
    for j in range(1,54):
        u=u*t/j
        w+=u
    w=hull(w,w+2*u*t/54)
    if k<0:w=w.inv()
    for _ in range(8):w=w*w
    return w
def exp(x):
    x=R(x)
    return hull(exponential(x.l),exponential(x.h))

def log_small(x):
    assert R(1)<=x<=R(2)
    h=(x-1)/(x+1)
    z=h*h
    p=h
    s=h
    for j in range(1,90):
        p=p*z
        s+=p/(2*j+1)
    return 2*hull(s,s+p*z/181/(1-z))
L2=log_small(R(2))
@lru_cache(None)
def logarithm(k):
    assert k>0
    j=0
    x=I(k,k)
    while x>2:x=x/2;j+=1
    while x<1:x=x*2;j-=1
    return j*L2+log_small(x)
def log(x):
    x=R(x)
    return hull(logarithm(x.l),logarithm(x.h))

def phi(x):
    x=R(x)
    return phi0*exp(-x*x/2)
def gamma(x):return phi(R(x)/5)/5

# Gaussian excess recursion R_j=25j/(x+R_(j+1)), all R_j positive.
# q(x)=[25/(x+R_1)] gamma(x). Valid for x>0, N(0,25).
@lru_cache(None)
def survival(k):
    x=I(k,k)
    assert x>0
    n=185
    b=hull(0,25*(n+1)/x)
    for j in range(n,0,-1):b=25*j/(x+b)
    return 25*gamma(x)/(x+b)
def q(x):
    x=R(x)
    return hull(survival(x.h),survival(x.l))

# Standard normal. Integrate the alternating exponential series from zero.
@lru_cache(None)
def standard(k):
    x=I(k,k)
    assert 0<=x<=6
    s=x
    t=x
    v=-x*x/2
    for i in range(1,166):
        t=t*v/i
        s+=t/(2*i+1)
    return R('.5')-phi0*hull(s,s+t*v/166/333)
def Q(x):
    x=R(x)
    return hull(standard(x.h),standard(x.l))

for x in row('1.2 3.2 4 5.4'):
    a,b=Q(x),q(5*x)
    assert a.h>=b.l and b.h>=a.l and a>0 and a.h-a.l<10**20
