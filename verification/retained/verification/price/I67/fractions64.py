"""Rational verification of all scalar inequalities in the separation test."""
from fractions import Fraction as Q
from math import factorial
from os import environ
assert __debug__ and 'WITS_SHARED_SLOT_FD' in environ
def lower(x,n=32):
    assert x>=0
    return sum(x**j/factorial(j) for j in range(n+1))
def upper(x,n=32):
    assert x>=0 and 2*x<=n+2
    return lower(x,n)+2*x**(n+1)/factorial(n+1)
def out(*v):
    # Display only. Every proof comparison uses integer fractions.
    print(*(format(float(x),'.10g') for x in v))
def alternating(x,n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))
def intgauss(x,n):
    return 2*x*sum((-x*x/2)**j/((2*j+1)*factorial(j)) for j in range(n+1))

G,r,beta,lam,eps,c,T=map(Q,['6.54','.21','2.8','.001','.005','2.57','1.6'])
s=r*r
d=G/2-r
b=beta-2*r-lam
a=2*r+eps
h=1/lower(G*(beta-2*r))
E2=2*G*G*h*(1+h)/(1-h)**3
assert 0<r<G/2 and 2*r<beta<=G/2 and G*(beta-2*r)>2
assert 1/lower(G*lam)<1-1/lower(G*G)
assert E2<eps*eps and 0<eps<b and a<1
C=G/(G-2*r)
assert 2*b-c>C/(4*(d+r)) and c>a
t=Q('.852')
assert 0<t<1 and t*t<(b-eps)/(d+r)
margin=(2*b-c)*d-1-b*b-C*(1-t)**2
assert margin>Q('.01')
gain=(c*(c-2*a)-4)/2
assert gain>Q('.21')
print('E2 upper, first-anchor margin lower, K/(d^2 I) lower')
out(E2,margin,gain)

assert 0<s<1 and r<T<beta-2*r
nu=G*(beta-2*r-T)
g=1/lower(nu)
F=(1+g)/(1-g)
assert F<Q('1.0123')
# Machin's formula and alternating series give the normalizing constant.
x=1/Q(5);y=1/Q(239)
pilo=16*alternating(x,11)-4*alternating(y,4)
pihi=16*alternating(x,12)-4*alternating(y,3)
pl=Q('.39894228');ph=Q('.39894229')
assert 2*pihi*pl*pl<1<2*pilo*ph*ph
P0=pl*intgauss(T,13);P1=ph*intgauss(T,14)
M0=P0-2*T*ph/lower(T*T/2)
M1=P1-2*T*pl/upper(T*T/2)
print('P and M endpoints, F upper')
out(P0,P1,M0,M1,F)
assert Q('.89040')<P0<P1<Q('.89041')
assert Q('.53545')<M0<M1<Q('.53546')
P0,P1,M0,M1,F=map(Q,['.89040','.89041','.53545','.53546','1.0123'])
E=1/upper(s*T*T/2)
J0=(P0-3*s*M1/2)/F
J1=3*M0*E/(2*F)
Jb=(P0-M1)*E/F
ct=2+1/(T*T-s)
q0=1+ct-M0-ct*P0
q1=1+(M1+ct*P1)/2
print('J0 J1 left, boundary, q0 q1 right')
out(J0,J1,Jb,q0,q1)
assert J0>Q('.8445') and J1>Q('.749') and Jb>Q('.331')
assert q0<Q('.728') and q1<Q('2.336')
J0,J1,Jb,q0,q1=map(Q,['.8445','.749','.331','.728','2.336'])
for u in [Q(0),4*s]:
    payment=(1+2*s-s*s)*P1+s*(2*r*ph*a*a+q0+q1*u)
    within=((2-s)*(J0+J1*u)+s*Jb-upper(s/2+u)*payment)/upper(s)
    print('u, within bound')
    out(u,within)
    assert within>Q('.615')
split=Q('3.968')
assert Q('3.80')-split/4==split-Q('1.16')>beta
print('PASS pure rational scalar test')
