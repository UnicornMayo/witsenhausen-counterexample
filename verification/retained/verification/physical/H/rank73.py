"""Independent Gaussian checks for refitted suffix interventions. Decimal inputs are exact."""
import os
if not __debug__ or not os.getenv("WITS_SHARED_SLOT_FD"): raise RuntimeError('supervised with assertions only')
from flint import arb as A,ctx
ctx.prec=272
def a(x): return x if isinstance(x,A) else A(str(x))
def row(s): return tuple(map(a,s.split()))
pi=A.pi()
def phi(t):return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t):return (t/A(2).sqrt()).erfc()/2
def q(t):return Q(t/5)
def g(t):return phi(t/5)/5
def show(*arg):print(*[x.str(12) if isinstance(x,A) else x for x in arg])
def sigmoid(t):return 1/(1+(-t).exp())

import flint

import math
def moment(q0,k):
    xs=[Q(q0)/phi(q0),1-q0*(Q(q0)/phi(q0))]
    for i in range(2,k+1):xs.append((i-1)*xs[i-2]-q0*xs[i-1])
    return xs[:k+1]
def approx(d,B,k=2,n=26):
    d,B=a(d),a(B)
    # q = y - d/2 - B/d. q<0 has parameter d/2-B/d, q>0 d/2+B/d.
    c=d/2-B/d; piv=d-c
    tensor=[[],[]]
    for ix,y in enumerate((c,piv)):
        res=[A(0)]*(k+1)
        for j in range(n):
            coeff=sum(math.comb(i,j)*(1<<(n-i-1)) for i in range(j,n))
            z=A(coeff)*((-1)**j)/(1<<n)
            for r,v in enumerate(moment(y+j*d,k)):res[r]+=v*z
        tensor[ix]=res
    # 1/(1+x) = truncation / (1-((1-x)/2)^n)
    factor=A(1).union(A(1)/(1-A(2)**(-n)))
    out=[(tensor[1][r]*factor+(-1)**r*tensor[0][r]*factor) for r in range(k+1)]
    return d*d*phi(c)*out[0],[t/out[0] for t in out]
def binary(d,B,n=26):
    d,B=a(d),a(B)
    risk,m=approx(d,B,2,n)
    return risk,1/d-d/4+((B/d)**2+2*B/d*m[1]+m[2])/d, a('.5')-(B/d+m[1])/d

def m(T):return 25*g(T)/q(T)-T
def simple(d,L):
    f,D,B=binary(d,L)
    return -f*D,f*(1-B)
X1,X2=row('40.09 40.76')
mu1,mu2=row('35.894 35.906023')
L1=(q(a('31.979'))-q(X1)).log(); L2=q(a('31.966')).log()
B1=L1-q(X1).log()
B2=L2-q(X2).log()+a('.0000014')
show('L',B1,B2,m(X1),m(X2))
def barrier(T,i,inv=False,at=None):
    low=i<0
    mu=mu1 if low!=inv else mu2
    L=(L1 if low else L2+a('.0000014'))-q(T).log()
    z=T-mu
    af=a('.99849') if low else a('1.00949')
    ae=a('.9977') if low else a('1.0081')
    m1=m(T)+(-a('.0000147') if low else 0)
    rf=i*a('.000001')
    def p(d):
        F,E=simple(d,L)
        force=a('.08')*(d-z-m1)-af*F-rf
        right=a('.04')*d*(d-2*z)+ae*E+(-a('.00061') if low else a('.000009'))
        h=z-a('4.47191')
        left=(a('.01945') if low else a('.0171')-(a('.010')+a('.08')*abs(h))**2/a('.84'))-a('.0192')*h
        return force,right-left,right,left

    d=at
    values=p(d)
    show('sign',T,i,inv,d,mu+d,*values)
    assert i*values[0]>a('.00002')
    if not inv:
        assert -i*values[1]>a('.00042')
        assert i*values[0]<a('.0001')
        assert a('.08')*(d-z)-ae*simple(d,L)[0]>0
assert B1>a('11.70') and B2<a('13.20')
assert m(X2)-a('.0000147')>a('.596') and m(X1)<a('.61')
assert X1-mu2>a('4.18') and X2-mu1<a('4.87')
assert a('10.5')*a('.0000014')<=a('.000014701')
assert X2/25+1/X2<a('1.66')
t,L=row('8.07 13.20')
d=t/4-1/t-(L*L+pi*pi)/t**3
C=a('.25')+1/t**2+3*(L**2+pi*pi)/t**4
u=1/t**2;K=(C*u).sqrt();s=a('.5')-L/t**2
show('derivative',d,C,u,K,s)
assert d>a('1.54') and C<a('.40') and u<a('.016') and K<a('.08') and s>a('.29')
assert d-C/d>a('1.27') and s-K/d>0 and a('.5')+K/d<a('.56')
assert a('.56')*a('1.66')<a('1.27')
assert (a('.08')*(a('9.5')-a('4.18')-a('.596'))+a('1e-6'))/a('.99849')<a('.39')
assert (a('1.0081')-a('.99849'))*a('.39')+a('1e-6')<a('.08')*a('.596')
assert a('.0192')+a('.16')*(a('.01')+a('.08')*a('.40'))/a('.84')<a('.028')
assert a('1.0081')*a('.266')*a('.39')/a('1.54')*a('1.66')+a('.028')<a('.08')*a('4.18')
barrier(X1,-1,True,a('8.07'))
barrier(X2,1,True,a('9.50'))
barrier(a('40.359'),-1,False,a('8.7007'))
barrier(a('40.386'),1,False,a('8.7190'))
w,W,r,R=row('44.5947 44.625023 40.359 40.386')
p=w-a('.0241')+a('.0176')*(w-a('.0241')-R)+a('4.15')
ratio=q(p)/(q(R)-q(p))
lower=w-a('.0241')
upper=W+a('.03854')*(a('48.78')-r)
show('coverage and bands',p,ratio,lower,upper)
assert p>a('48.79') and ratio<a('2.9e-7')
assert lower>a('44.55') and upper<a('44.97')
assert mu1-a('.0313')>a('35.84') and mu2+a('.34')<a('36.26')
assert a('.092')+a('.08')*a('4.85')*a('.34')<a('.225')
assert a('8.10')-a('.00002275')>a('8.09')
assert a('40.37166')-r<a('.0155') and R-a('40.37166')<a('.0155')
print('PASS. Single pair of signed decisions, original ranks and true outer source.')
