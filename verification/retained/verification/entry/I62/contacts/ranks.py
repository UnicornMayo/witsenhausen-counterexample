"""Rational inequalities for short branches and switch tests."""
from fractions import Fraction as F
from os import environ
if not __debug__: raise RuntimeError('Enable assertions')
def r(x):return F(str(x))
def ck(name,*v):
    print(name,'least gap x10^9',min(v)*10**9//1)
    assert min(v)>0
a,f,H,p=map(r,[.04,.038,4.75,.17])
def R(x):return f*x*x-a*(x-1)**2
def L(t):return 1-t*t/(1-t*t/2)**2
ck('movement',L(r(.43))-R(20),L(r(.50))-R(H/r(.43)),r(.31)*(2-2*r(.59)**2/3)-R(H/r(.50)),
   f*H**2-p-a*(r(8.60)-H)**2)
for row in [(5.70,7.70,2.38,4.19),(6.02,7.35,2.54,4.04),(5.10,8.06,2.08,4.36),(5.45,8.60,2.28,4.61)]:
    l,u,v,w=map(r,row)
    ck('cuts '+str(row),f*(l-v)**2-p-a*v*v,f*w*w-p-a*(u-w)**2)
d=r(5.70)
q=r(.039573)
ck('contacts',2*r(.560)-3*p-a*r(3.85)**2,
    2*r(.341)-r(.68),d*(1-r(.132))-r(4.947),
   (f*r(.56)**2-a*r(.44)**2)*d*d-r(.11),
   d*(1-r(.098)*r(.44)-r(.132)*r(.56))-r(5.03))
ck('incoming',d-q*r(4.19)-r(5.534),d*(1-q)-(r(.132)-q)*r(4.19)-r(5.08),
   d*(1-q)-(r(.132)-q)*r(.56)*d-r(5.179),
   r(.16)-q*r(4.04),r(.43)-r(.098)*r(4.19))
for t,K in [(5.10,.040),(5.45,.053)]:
    v=r(K)
    ck('later endpoint '+str(t),4*v*(r(.268)-r(.7)*v)-(r(.08)*(r(t)-r(2.75)))**2)
print('PASS')
