"""Gaussian overlap moments via positive Mills ratios and geometric quadrature."""
from flint import arb as R,arb_poly as P,ctx
from math import factorial,comb
ctx.prec=192
import os
if not __debug__: raise RuntimeError('Enable assertions')
def r(x):return R(str(x)) if not isinstance(x,R) else x
def iv(a,b):return r(a).union(r(b))
def pm(a):return R(0,r(a))
def lo(x):return x.lower()
def hi(x):return x.upper()
def bins(a,b,n):
 a,b=r(a),r(b)
 return [iv(a+(b-a)*j/n,a+(b-a)*(j+1)/n) for j in range(n)]
PI=R.pi()
s=r('.364')
half=R(1)/2
def Q(z):return (z/R(2).sqrt()).erfc()/2
def phi(z):return (-z*z/2).exp()/(2*PI).sqrt()


from functools import lru_cache
@lru_cache(None)
def coef(n):
 return [sum((-2)**i*comb(j,i)*2*3**(n-1-j) for j in range(i,n)) for i in range(n)]
def moments(x,p):
 # Integral over t>0 of t^k*exp(-x*t-t^2/2). Backward positive ratios for large x.
 assert x>0
 if x<10 and p>=10:
  v=Q(x)/phi(x)
  m=[v,1-x*v]
  for j in range(2,p+1):m.append((j-1)*m[-2]-x*m[-1])
 else:
  m=[R(1)]
  tail=p+(11 if x>=12 else 54)
  z=iv(0,(tail+1)/x)
  for i in reversed(range(1,tail+1)):
   z=i/(x+z)
   if i<=p:m.append(z)
  m[0]=1/(x+z)
  m[1:]=m[:0:-1]
  for i in range(1,p+1):m[i]*=m[i-1]
 assert all(t>0 for t in m)
 return m
half_bound=None
def use_power_bounds():
 global half_bound
 from pathlib import Path
 import sys
 v=Path(os.environ['SIGNALING_ROOT']).parent/'verification' if 'SIGNALING_ROOT' in os.environ else Path(__file__).resolve().parents[3]
 sys.path.insert(0,str(v/'methods'))
 from Binary import power_half
 half_bound=power_half

def halves(d,l,p,n):
 if half_bound is not None:
  return half_bound(d/2+l/d,d,p),half_bound(d/2-l/d,d,p)
 assert d>0
 h=l/d
 def halfnum(t):
  v=[R(0)]*(p+1)
  for i,c in enumerate(coef(n)):
   m=moments(t+d*i,p)
   v=[w+c*a for a,w in zip(m,v)]
  return [w/iv(3**n-1,3**n+1) for w in v]
 return halfnum(d/2+h),halfnum(d/2-h)
def corner(d,l,p,n):
 q=l/d
 a,b=halves(d,l,p,n)
 t=[(r1+(-1)**k*r2)*d**k for k,(r1,r2) in enumerate(zip(a,b))]
 T=[R(1)]
 if p>0:
  pw=[R(1)]
  for j in range(p):pw.append(pw[-1]*l)
  for j in range(1,p+1):T.append(sum(t[i]*comb(j,i)*pw[j-i] for i in range(j+1))/t[0])
 return d*(-q*q/2).exp()*t[0],T

# Both the even moments and oriented positive odd moments of s+l
# increase in d and in |l|. The normalization increases in d, decreases in |l|.
def table(d,l,p,n):
 a,b=lo(d),hi(d)
 q=lo(abs(l)).max(R(0));w=hi(abs(l))
 c=corner(a,q,p,n)[1];f=corner(b,w,p,n)[1]
 T=[iv(x,y) for x,y in zip(c,f)]
 sign=R(1) if l>=0 else -R(1) if l<=0 else pm(1)
 T=[z if k%2==0 else sign*z for k,z in enumerate(T)]
 return T
def raw(d,l,j):
 if half_bound is not None:assert j<=6
 T=table(d,l,j,21)
 return [x*iv(1/hi(d)**(2*k),1/lo(d)**(2*k)) for k,x in enumerate(T)]

def integrals(d,l,n=21):
 z=lo(abs(l)).max(R(0));w=hi(abs(l))
 H=iv(corner(lo(d),w,0,n)[0],corner(hi(d),z,0,n)[0])
 return [H*x*iv(1/hi(d)**k,1/lo(d)**k) for k,x in enumerate(table(d,l,4,n))]
def point(d,L):
 a,b=halves(d,L,2,14)
 v=d*phi(d/2-L/d)
 c=L/d
 f=v*(a[0]+b[0])
 g=c*f+v*(a[1]-b[1])
 y=v*(a[2]+b[2])+2*c*g-c*c*f
 return d*f,(d*d/4-1)*f-y,d*f/2-g,d*d*y/f
