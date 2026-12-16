"""Rational moment comparison of two populations. No sampling in the observation."""
import compact29 as cp
from compact29 import R,P,ctx,r,iv,pm,lo,hi,s,half,factorial
from math import comb
def precise(d,l,j):
 old=ctx.prec
 try:
  ctx.prec=max(old,192 if cp.half_bound is not None else 440)
  return cp.raw(d,l,j)
 finally:ctx.prec=old

# Lists are ascending powers of the posterior point probability alpha.
def prod(x,y):
 z=[P([0]) for _ in range(len(x)+len(y)-1)]
 for i,a in enumerate(x):
  for j,b in enumerate(y):z[i+j]+=a*b
 return z
def errxy(x,y):
 a,b=x;c,d=y
 return a*d+b*c+b*d
def extent(x):
 return hi(abs(x))
def pair(d,l,m,n,K=10,J=7):
 assert 6<d<r(9.01) and abs(l)<r(8.71)
 assert 6<=J<=K<=12
 assert all(hi(a[1])<r('.01') and hi(abs(a[0]))<r(.3641) and a[5]>0 for a in (m,n))
 u=1/d;u2=u*u
 # Mixed moments of xi and alpha.
 m0=precise(d,l,4*J+8)
 M=[m0]
 for j in range(1,5):
  v=M[-1]
  M.append([((j-half)*v[i]-v[i+1]+u2*i*v[i-1])/j for i in range(len(v)-1)])
 def avg(p,s=1):
  if not isinstance(p,list):p=[p]
  z=R(0)
  for j,q in enumerate(p):
   assert q.degree()<len(M[j])
   z+=sum(q[i]*M[j][i]*(s**(i%2)) for i in range(q.degree()+1))
  return z
 def norm(p):
  v=hi(avg(prod(p,p) if isinstance(p,list) else p*p))
  assert v>=0 and v.is_finite()
  return hi(v.sqrt())
 def ball(p,e):return (norm(p),e)
 X=P([half,1]);Y=P([half,-1]);v=P([0,1])
 z=extent(l)
 assert lo(d)**2>2*z
 y=z/lo(d)+2
 assert y**4+6*y*y+3<lo(d)**4
 eg=(hi(d)/2+z/hi(d)+half).exp()/(1-s)
 H=[P([1]),X]
 for j in range(1,K+1):H.append(X*H[-1]-u2*j*H[-2])
 # Signed expansion to order K, nonlinear numerators at degree J.
 def base(a,o):
  A=B=C=P([0]);T=L=R(0)
  for j in range(2,K+1):
   mj=a[j-1]*o**j if j<=5 else (pm(hi(a[5])*s**(j-6)) if j%2 else iv(0,hi(a[5])*s**(j-6)))
   mul=mj*d**j/factorial(j)
   Tj=avg((Y*Y-u2)*H[j+1]-j*u2*Y*H[j]-j*u2**2*H[j-1],o)
   Lj=avg((j-1)*u2*H[j]-Y*H[j+1],o)
   T+=Tj*mul;L+=Lj*mul
   if j<=J:
    A+=mul*H[j]
    B+=mul*j*u2*H[j-1]
    C+=mul*j*(j-1)*u2**2*H[j-2]
  g=eg*hi(a[5])*s**(K-5)
  T+=pm(g*(norm((X if o==1 else Y)*((Y if o==1 else X)**2-u2))+norm(Y if o==1 else X)*(hi(u)+hi(u2))))
  L+=pm(g*(norm(X*Y+u2)+hi(u)+hi(u2)))
  def reflect(h):
   return P([h[j]*o**j for j in range(h.degree()+1)])
  return T,L,reflect(A),reflect(B),reflect(C),eg*hi(a[5])*s**(J-5)
 ta,la,a,b,c,g=base(m,1)
 tb,lb,f,k,q,h=base(n,-1)
 D=X*Y-u2
 da=f-a
 rr=[a,da]
 dd=g+h;dr=(g*g+h*h).sqrt()
 du=hi(u);dw=hi(u2)
 C=r('.005').exp()
 Delta=ball(da,dd);W=ball(v*da,dd)
 R0=ball(rr,dr)
 center=avg(rr).mid()
 assert center>r('-.5')
 rdev=norm([a-center,da])+dr
 # Approximate the denominator by one positive number, control the difference in RMS.
 def estimate(qp,res):
  return avg(qp)/(1+center)+pm(C*(res+norm(qp)*rdev/(1+center)))
 U=(u2-Y*(1+X))*b+Y*c
 V=(u2-X*(1+Y))*k+X*q
 correction=[da*U+2*b*k-c*k-b*q,-D*da**2-da*(U+V),D*da**2]
 cost=(errxy(Delta,Delta)/4+errxy(W,W))/4
 cost+=errxy(Delta,ball([U,-U-V],(3*du+3*dw/2)*dr))
 cost+=2*errxy(ball(b,du*g),ball(k,du*h))+errxy(ball(c,dw*g),ball(k,du*h))+errxy(ball(b,du*g),ball(q,dw*h))
 ft=estimate(correction,cost)
 def energy(A,I,F,g,h,sign):
  ac=avg(A).mid();assert ac>r('-.5')
  Z=sign*I*da
  co=prod(rr,F)
  co=[-p for p in co]
  co[0]+=Z*(1/(1+ac))
  di=(3*du/2+dw)*g
  df=3*dd/2+di+(5*du/2+dw)*h
  res=C*errxy(ball(I,di),Delta)+C/(1+ac)*norm(Z)*(norm(A-ac)+g)
  res+=errxy(R0,ball(F,df))
  return estimate(co,res)
 I=X*b-c;J0=Y*k-q
 fl=energy(a,I,[Y*da+I-(1+Y)*k+q,-Y*da],g,h,1)
 fr=energy(f,J0,[J0-(1+X)*b+c,-X*da],h,g,-1)
 T0=avg(D);L0=avg(Y);R1=avg(X)
 assert min(lo(vv) for vv in (T0,L0,R1))>0
 return [1+(ta+tb+ft)/T0,1+(la-lb+fl)/L0,1+(lb-la+fr)/R1]


from functools import lru_cache
from spacing26 import cap,Out
from flint import arb_mat as Mat
ctx.prec=192
Z=R(0);I=R(1)
def flip(X):return [-X[0],X[1],-X[2],X[3],-X[4],X[5]]
def positive(a,b):return iv(lo(a)*lo(b),hi(a)*hi(b))
def check_vec(X,Y):
 assert len(X)==len(Y)
 return [cap(a,b) for a,b in zip(X,Y)]
def span(a):return iv(min(lo(x) for x in a),max(hi(x) for x in a))

from integral import integrals as pointint
def stats(d,l):
 assert d>0
 B,T,U,V,W=pointint(d,l)
 Q=(d*d/4-1)*B-U
 assert Q>0
 a=(d*B/2+((d*d/4+1)*U-W)/d)/Q
 b=(V-(d*d/4+1)*T)/(d*Q)
 v=[(-d*d/8-(2*cp.PI).log()/2+l/2+Q.log(),a-d/4,b+half)]
 for j in [-1,1]:
  A=d*B/2+j*T
  assert A>0
  v.append((A/Q,((B+U)/2+j*(V-T)/d-A*a)/Q,(-T/2+j*(B-U)/d-A*b)/Q))
 return v

def tail_rate(h,v,R,s,t):
 b=t*(1-t)
 u=(((h*h+4/b).sqrt()-h)/2).max(s)
 p=cp.PI
 return (((p*t)/(p*t).sin())*(((1-t)*(R.log()+v/2)-b*u*u/2).exp())*(u+h)/(2*p).sqrt()).sqrt()
def own(R,g):
 h=r(.364);V=r(.003008)
 w=V*((V+h*h)/2).exp()
 rates=[r(x) for x in ([.05,.065,.09] if g==0 else [.06,.10,.16,.24,.28])]
 return min(hi((w+tail_rate(h,V,R,r(g),t))**2) for t in rates)
def adapt(self):
 assert r('6.6')<self.d[-1]<r('8.2') and 0<self.l[-1]<8
 assert self.alpha>r('2.64') and self.t[-1]>r('15.34') and self.c[-1]>r('2.07')
 # Own price and possible errors from the unrestricted continuation.
 q=lo(self.q[-1]);v=lo(self.c[-1])
 def ratio(z):
  u=cp.Q((q+v+z)/5)
  return u/(cp.Q(q/5)-u)
 a=hi(ratio(r(4.209)).min(r(.00445)));b=hi(ratio(lo(self.alpha)).min(r(.028)))
 self.a=a;self.b=b
 self.T=cap(self.T,iv(-r(.08)*max(hi(a*r(5.60)),hi(b*r(.80))),r(.08)*r(6.35)*max(a,b)))
 self.v[-1]=cap(self.v[-1],iv(0,max(own(a,0),own(b,4.60))))
 def fees(d,e):
  inner=(d>r(6.6) and d<r(8.2) and e>0 and e<8)
  return ([r(x) for x in ([5.315,3.335,1.673] if inner else [11.88,5.01,1.89])],
          [r(x) for x in ([1.26e-7,8.69e-8,3.76e-8] if inner else [4.70e-5,2.40e-5,6.90e-6])])
 x,y=fees(self.d[-1],self.l[-1])
 self.fe=[hi((a*i).max(b*j)) for i,j in zip(x,y)]
 self.corr[-1]=[cap(v,1+iv(*e)+pm(z)) for v,e,z in zip(self.corr[-1],[(-.019,.039),(-.053,.031),(-.024,.039)],self.fe)]
