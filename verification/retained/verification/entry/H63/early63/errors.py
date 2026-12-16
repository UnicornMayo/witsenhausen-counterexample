"""Continuous error and intermediate displacement. No stored tables."""
from os import environ
from math import comb,factorial
from flint import fmpq as F, fmpq_poly as P, arb as A, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=320
def f(x):
    n,d=str(x).split('.')
    return F(int(n+d),10**len(d))
def dot(V,W):
    return sum(x*y for x,y in zip(V,W))
def mult(V,W):
    return [sum(v*W[k-i] for i,v in enumerate(V) if 0<=k-i<len(W)) for k in range(len(V)+len(W)-1)]
def sub(V,W):
    return [v-w for v,w in zip(V+[0]*len(W),W+[0]*len(V))]
def expect(V,h):
    M=[1,h]
    for j in range(1,len(V)):
        M.append(h*M[-1]+j*M[-2])
    return dot(V,M)
def sq(V,h):
    return expect(mult(V,V),h)
def trial(t,cp,cm,hp,hm,T):
    R=sub(hp,mult(cp,T))
    S=sub(hm,mult(cm,T))
    E=expect(mult(T,sub([-v for v in hp],R)),t/2)+expect(mult(T,sub([-v for v in hm],S)),-t/2)
    return E,sq(R,t)+sq(S,-t),2*expect(mult(R,S),t*0)
def bern(label,B,l,r):
    D=B(P([l,r-l])); n=D.degree()
    vals=[sum(D[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
    print(label,n,'min floor in 1e-9 units',int((min(vals)*10**9).floor()))
    assert min(vals)>0
t=P([0,1]);u=t*t
alpha,beta,r=f(1.4),f(.7),f(.59)
assert 4*alpha*(beta-F(1,2))*(1-r*r/8)**2>1
k=1-beta*u;l=1+alpha*u
# T_i x^i, even coefficients multiplied by t
T=[F(z,10**10)*(1 if j%2 else t) for j,z in enumerate(
[1912820365,6074211809,2549167243,-1049450625,-397053013,96540941,23153765,-4099621,-435351,62240])]
E,V,W=trial(t,[-1+u/5,t],[l],[t*u/5,u],[0],T)
# C >= u; exp(u/2) positive tail, exp(-u/4) alternating.
B=(1-u/4+u**2/32)*(V*(sum((u/2)**j/factorial(j) for j in range(7))+2*(u/2)**7/factorial(7))+W)
R=f(.625)+f(.115)*u
D=u*(u*(2-k-R)+E)-B
assert all(D[j]==0 for j in range(4))
assert all(D[j]==0 for j in range(1,D.degree()+1,2))
bern('energy',P([D[j] for j in range(4,D.degree()+1,2)]),0,r*r)
a=f(.04);D0=f(8.6)
Q=u*R+k*f(.27)-l*f(.17)
for name,H in [('single',Q-2*a*t*(f(4.4)-t)),
               ('pair',(D0-t)*(Q-a*t*(D0-t))+f(.1)*t)]:
    for l0,r0 in [(0,f(.5)),(f(.5),f(.55)),(f(.55),r)]:
        bern(name,H,l0,r0)
def d(x):return A(str(x))
h=d(1.09)
T=[d(x) for x in ['.24685','.55376','.16264','-.05620','-.0157864','.0029546','.00042038','-.000056918']]
L=h*(4-h)
eta=d(.70)
assert (L-eta)*h>(eta*h+h*h/2-1).exp()
assert 2*eta*(-h*h/8).exp()>d(1.2)
E,V,W=trial(h,[-h/2,1],[L],[1-h*h/2,h],[0],T)
lower=2*h-d(.17)*L+E-(-h*h/4).exp()*((h*h/2).exp()*V+W)/d(1.2)
print('intermediate force',lower.str(14))
assert lower>d(.44)
def curv(n):
    v=F(0)
    for i in range(59,0,-1):
        v=i*(n-1)/(n-1+v)
    return 4*(n-1)/(n-1+v)-2
assert curv(2)>f(.62) and curv(3)>f(1.031) and curv(4)>f(1.24)
q=A(2).sqrt()
for U,V,W in [(.82,1.09,.391),(1.09,1.52,.44)]:
    x,y,z=map(d,(U,V,W))
    if U==.82:assert x*(d(.5795)-d(.15)*x*x)>z
    def Y(t):return d(.17)+d(.04)*t*(d(8.8)-t)
    assert Y(x)>d(.35)
    w=q*(y-x)
    A1=d(.04)*(d(8.6)-x)+d(.17)/(d(8.6)-x)
    A2=d(.08)*(d(4.4)-y)*w.cos()+q*(Y(y)-d(.31))*w.sin()
    print('transport',U,V,A1.str(12),A2.str(12),W)
    assert w<A.pi()/2 and A1<z and A2<z
print('PASS')
