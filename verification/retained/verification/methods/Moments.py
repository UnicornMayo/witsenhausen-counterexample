"""Two common-report bounds on the full Gaussian line. Python 3.10+, rational arithmetic."""
from fractions import Fraction as F
from math import comb, factorial
from functools import cache
if not __debug__: raise RuntimeError("Enable assertions")

def mills(z,n):
    # I_0(sqrt(z))/sqrt(z), replacing I_n/I_{n-1} by 0.
    r=F(0)
    for j in range(n-1,0,-1): r=F(j,z)/(1+r)
    return 1/(z*(1+r))

class P(dict):
    """Finite polynomials with keys (power of t, power of x)."""
    def __add__(self,q):
        r=P(self)
        for j,v in poly(q).items(): r[j]=r.get(j,0)+v
        return r
    __radd__=__add__
    def __mul__(self,q):
        r=P()
        for (a,b),v in self.items():
            for (i,j),w in poly(q).items():
                key=(a+i,b+j)
                r[key]=r.get(key,0)+v*w
        return r
    __rmul__=__mul__
    def __neg__(self): return self*(-1)
    def __sub__(self,q): return self+(-poly(q))
    def __rsub__(self,q): return poly(q)+(-self)
    def __pow__(self,n):
        r=poly(1)
        for _ in range(n): r=r*self
        return r

def poly(c): return c if isinstance(c,P) else P({(0,0):F(c)})
t=P({(1,0):F(1)})
x=P({(0,1):F(1)})
u=t*t
B=x*x+2
g=F(4,3)
grid=(-2*g,-g,g,2*g)
ts=tuple(map(F,("-1.52","-.59",".59","1.52")))

def basis(x,j,grid):
    V=poly(1)
    for k in grid:
        if k!=j: V=V*(x-k)*F(1,j-k)
    return V

def interpolate(a,h,m,n):
    # The auxiliary interpolant need not approximate the exponential rigorously.
    def value(f,t,x):
        return sum(c*t**i*x**j for (i,j),c in poly(f).items())
    V=P()
    for j in grid:
        U=P()
        for z in ts:
            w=-z*j-z*z/2
            A=sum(w**k/factorial(k) for k in range(19))
            H=value(a,z,j)+A*value(h,z,j)
            C=value(m,z,j)+A*value(n,z,j)
            v=(j*j+2)*H/C
            U+=basis(t,z,ts)*round(v,6)
        V+=U*basis(x,j,grid)
    assert sum(c!=0 for c in V.values())<=8 and all(max(key)<=3 for key,c in V.items())
    return V

def rows(d):
    k=F('3.9')-F('.6')*u
    b=(1-F('.4')*u)**3
    if d==1:
        a,h,m,n,K=1+t*x,-b,x,t*k-b*(x+t),2-F('.17')*k
    else:
        a,h,m,n,K=u*(x+t*F('.7')),0,t*x-1+u*F('.7'),1+u*F('1.4'),F('.375')+u*F('.585')
    V=interpolate(a,h,m,n)
    eta=F(2) if d==1 else F(3,2)
    T=t**d
    L=a*B-m*V
    W=h*B-(n-eta*T)*V
    return K,[(1,L**2*(1/eta)),(0,2*L*W*(1/eta)+T*m*V**2),(-1,W**2*(1/eta)+T*(n-eta*T)*V**2)]

@cache
def reduce_power(r,i,j):
    # E[x^j exp(r(tx+u/2))/B^i]. Each tuple gives an integral, t power and factor.
    if j<=1: return ((i,j,j,r**j),)
    def shift(seq,e,c):
        return tuple((a,b,m+e,z*c) for a,b,m,z in seq)
    if i:
        return reduce_power(r,i-1,j-2)+shift(reduce_power(r,i,j-2),0,-2)
    return shift(reduce_power(r,0,j-1),1,r)+shift(reduce_power(r,0,j-2),0,j-1)

def forms(d):
    K,parts=rows(d)
    out={}
    for r,f in parts:
        for (m,j),c in f.items():
            if not c:continue
            assert j<=8 and (m+j)%2==0
            for i,b,h,z in reduce_power(r,2,j):
                assert (m+h)%2==0
                key=(r,i,b,(m+h)//2)
                out[key]=out.get(key,0)+z*c
    return K,{k:c for k,c in out.items() if c}

def coeffs(d,N,U,s):
    K,parts=forms(d)
    @cache
    def I(i,b):
        if not i:return F(1)
        if b:return (I(i-1,b-1)-2*I(i,b-1))/(2*b-1)
        return s if i==1 else (1-s)/4
    @cache
    def J(r,i,b,m):
        if m<0:return F(0)
        if not m:return I(i,b)
        return (r*J(r,i,b,m-1)+r*r*J(r,i,b+1,m-1))/(2*m)
    def cost(n):
        return sum(c*J(r,i,b,n-h) for (r,i,b,h),c in parts.items())
    assert all(cost(n)==0 for n in range(d))
    error=F(0)
    for (r,i,b,h),c in parts.items():
        m=N+d+1-h
        assert m>=1 and 2*U<=m+1
        error+=2*abs(c*J(r,i,b,m))*U**(N+1)
    assert error<F('.0001')
    print('row',d,'degree',N,'Mills',s,'terms',len(parts),'remainder below',int(error*10**9)+1,'billionths')
    return [K.get((2*j,0),0)-cost(j+d) for j in range(N+1)]

def floor_bernstein(c,l,h):
    N=len(c)-1
    p=[(h-l)**j*sum(comb(i,j)*l**(i-j)*c[i] for i in range(j,N+1)) for j in range(N+1)]
    return min(sum(p[i]*F(comb(k,i),comb(N,i)) for i in range(k+1)) for k in range(N+1))

def main():
    h,r=F('.59'),F('1.52')
    exp_upper=lambda x:sum(x**i/factorial(i) for i in range(13))+x**13/factorial(13)/(1-x/14)
    k=lambda t:F('3.9')-F('.6')*t*t
    b=lambda t:(1-F('.4')*t*t)**3
    assert sum(F(1,factorial(i)) for i in range(6))>F('2.7')
    assert b(r)>0 and 2*F('.4')*r*r<2
    assert k(0)-b(0)-F('1.7')/F('2.7')>2
    assert k(r)-b(r)-(exp_upper(r*r/2)-b(r))/(F('2.7')*r*r)>2
    assert F('1.4')+F('.2')/(1+F('.2')*h*h)>F('1.5')
    assert F('.3789')<mills(2,18)<mills(2,19)<F('.3790')
    for s in map(F,('.3789','.3790')):
        v=coeffs(1,15,r*r,s)
        for l,H,a,m,goal in [(0,h,'.528','0','.00030'),(h,r,'.5855','-.165','.00024'),(0,h,'0','0','.0017')]:
            w=list(v) if a!='0' else coeffs(2,5,h*h,s)
            w[0]-=F(a)
            w[1]-=F(m)
            bound=floor_bernstein(w,l*l,H*H)
            assert bound>F(goal)
            print('Mills input',s,'row',a,m,'floor in millionths',int(bound*10**6))
    assert k(h)>F('3.5')
    for y in (h,r):
        assert y*(F('.5855')-F('.165')*y*y)>F('.310') and y*k(y)>2
    # Remaining scalar consequences from Entry, Section 6 and Appendix D.
    for p,L in (('.11','.098'),('.13','.108'),('.17','.132')):
        assert F('.528')+F('3.5')*(F('.17')-F(p))>F('.08')*(1/F(L)-1)
    d=F('4.75')
    assert F('1.5')*(1-h*h/2)**2>1 and d/F('.40')<20
    assert 6*F('.002')*d<2*F('.08')*F('.40')
    assert 1-F('1.5')*h*h>F('.76')-F('.002')*(20-d/h)**2
    for z,c in ((1,'.62'),(2,'1.031'),(F('2.5'),'1.149'),(3,'1.24')):
        assert 4*z*mills(z,24)-2>F(c)
    print('PASS exact rational coefficients, full-line remainder < 0.0001 and contact consequences')
if __name__=='__main__': main()
