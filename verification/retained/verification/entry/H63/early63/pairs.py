"""Binary and rank inequalities by half-normal moments. Supervised finite proof."""
from os import environ
from math import comb
from flint import arb as A, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=320
def a(x):return x if isinstance(x,A) else A(str(x))
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x):return (x/A(2).sqrt()).erfc()/2
n=15
unc=A(1,A(3)**(-n))
def moments(j,t):
    t=a(t); j=a(j)
    b=j.log()/t
    M=N=0
    for e,W in [(1,j),(-1,1)]:
        for i in range(n):
            # r=abs(y-b), incident smaller likelihood = W phi(r+h).
            h=t/2+e*b
            H=h+i*t
            m=(i*t*(h+i*t/2)).exp()*Q(H)
            m1=phi(h)-H*m
            m2=m-H*m1
            k=sum(A(comb(p,i))*2*(-2)**i/3**(p+1) for p in range(i,n))
            M+=k*W*m
            N+=k*W*(b*b*m+2*b*e*m1+m2)
    B=t*t*M/unc
    c=t*t*N/(unc*(M/unc))
    print('price,second moment',j.str(3),t.str(4),B.str(10),c.str(10))
    assert B>0 and c>0
    return B,c
def diagonal(j,s,t,H):
    s,t,H=map(a,(s,t,H))
    B,c=moments(j,t)
    def F(d):return B*(d/t)*((t*t-d*d)/8+c*(t**(-2)-d**(-2))/2).exp()
    assert 4/s**2+4*c/s**4<1
    print('end,mid,threshold',(F(s)+F(2*t-s)).str(10),(2*B).str(10),H.str(9))
    assert 2*B>H and F(s)+F(2*t-s)>H
    return F,B,c
def two(j,s,t,K,L,floors):
    s,t,K,L=map(a,(s,t,K,L))
    def price(x):return K+a(.04)*x*(L-x) if L>0 else K
    for x,low in zip((s,t),floors,strict=True):
        B,_=moments(j,x)
        assert B>price(x) and B>a(low)
    if L>0:
        assert t<L/2
        assert 2/t**2>a(.08)/price(s)+(a(.04)*(L-2*s)/price(s))**2
two(1,1.50,3.60,.68,0,(.696,.697))
two(3,1.52,3.16,.68,8.80,(1.132,1.411))
F,B,c=diagonal(1,3.60,4.60,.68)
assert B>a(.3448) and c<a(5.65) and F(a(3.60))+F(a(5.60))>a(.813)
G,D0,c0=diagonal(2,3.16,4.03,'1.499636')
assert D0>a(.7527) and c0<a(5.327) and G(a(3.16))+G(a(4.90))>a(1.529)
a0=a(.04)
print('tangent charges',F(a(3.16)),F(a(4)),F(a(5)),c)
assert c<7
assert a(.25)-c/32-c/256>0
D=F(a(5))*(a(.2)-a(1.25)+c/125)
for P,H in [(.17,2.20),(.13,2.38)]:
    P,H=map(a,(P,H))
    s=a(3.16)
    z=2*P+a0*s*(2*H-s)
    assert H<s and F(s)>a(.54)>a(.50)>z and F(a(4))>a(.54)
    gap=F(a(5))-5*D-2*P-(D-2*a0*H)**2/(4*a0)
    print('protected',H,gap)
    assert gap>a(.015)
print('PASS')
