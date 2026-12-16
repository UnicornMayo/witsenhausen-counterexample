"""Fifth center by quadratic lower supports and four signs.
Scalar Arb inequalities only. No trial panels are imported.
"""
from flint import arb as R,ctx
import os
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=320
def n(x):return R(str(x))
one=R(1);p=R.pi()
def lo(x):return x.lower()
def hi(x):return x.upper()
def rad(x):return R(0,x)
def phi(t):return (-t*t/2).exp()/(2*p).sqrt()
def Q(t):return (t/R(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def den(x):return phi(x/5)/5
def show(name,*values):print(name,*[v.str(13) for v in values])
def moments(x):
    m=25*den(x)/q(x)
    return m-x,25-x*(m-x)
def pol(r):
    # T_r(1+2w)
    T=[1];U=[1,2]
    for j in range(1,r):
        T,U=U,[2*((U[k] if k<len(U) else 0)+2*(U[k-1] if k>0 else 0))-(T[k] if k<len(T) else 0) for k in range(j+2)]
    return sum(U),[x*(-1)**i for i,x in enumerate(U)]
def f(d,L):
    m,T=pol(15)
    V=[m-T[0]]
    for x in T[1:-1]:V.append(-x-V[-1])
    assert -T[-1]==V[-1]
    c=d/2-L/d
    assert c>0
    def moments0(q):
        out=[R(0) for j in range(3)]
        for i,x in enumerate(V):
            u=q+i*d
            y=Q(u)/phi(u)
            z=1-u*y
            for j,a in enumerate((y,z,y-u*z)):out[j]+=x*a
        return [x/(m+rad(1)) for x in out]
    l= moments0(c)
    r= moments0(d-c)
    z=l[0]+r[0]
    m1=(r[1]-l[1])/z
    m2=(r[2]+l[2])/z
    u=L/d
    return d**2*phi(c)*z,1/d-d/4+(u**2+2*u*m1+m2)/d,n(".5")-(u+m1)/d
