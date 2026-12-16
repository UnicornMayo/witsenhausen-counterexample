"""Directed scalar tests for physical pressures."""
from flint import arb as R,ctx
import os
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=128
def r(n):return n if isinstance(n,R) else R(str(n))
def h(a,b):return r(a).union(r(b))
def pm(x):return R(0,r(x))
def phi(z):return (-(z*z)/2).exp()/(2*R.pi()).sqrt()
def Q(z):return (z/R(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def rng(*arg):print(*((t.lower().str(7),t.upper().str(7)) if isinstance(t,R) else t for t in arg),flush=True)
from integral import point
iv=h
lo=lambda x:x.lower()
hi=lambda x:x.upper()
class Out(Exception):pass
def cap(x,*vals):
 for v in vals:
  assert x.is_finite() and v.is_finite(),(x,v)
  if not x.overlaps(v):raise Out(x,v)
  x=x.intersection(v)
 return x
def mean(x,L):
 assert L>0
 return 5*(phi(x/5)-phi((x+L)/5))/(q(x)-q(x+L))-x
def src(x,L):return iv(mean(hi(x),lo(L)),mean(lo(x),hi(L)))
def ell(x,m,n):
 def log(a,b,c):return ((q(a-b)-q(a))/(q(a)-q(a+c))).log()
 return iv(log(lo(x),lo(m),hi(n)),log(hi(x),hi(m),lo(n)))
def fixed():
 assert r('.17')+r('.04')*r('.04330')*r('4.61')**2<r('.21')
 assert r('.21')+r('.04')*r('.04330')*r('9.02')**2<r('.08')*r('.92')*r('4.92')
 d=r('4.91');t=r('.176');a=1/d**2
 pi=R.pi();u=t*t+pi*pi*a*a;b=1/r(4)-a-u
 assert b>0 and t*t+5*pi*pi*a*a<1/r(4)
 assert a/2+(1/r(4)+a)*u<b/4
 assert t*(1+(2*a+u)/b)<r('.5')
 assert r('.554')<r('.175')*d*d and r('8.518')<r('.175')*r('6.98')**2
 assert r('8.518')<d*d/2
 for s in [d,r('6.98')]:
  f=(pi/2).sqrt()*s*(-s**2*(r('.5')-r('.175'))**2/2-pi**2/(2*s**2)).exp()
  assert f*r('.91')/2>r('.211')
 assert r('.04330')*r('4.40')+r('4.209')<r('4.40')
def corr(d,L):
 pi=R.pi()
 a=iv(1/hi(d)**2,1/lo(d)**2)
 t=cap(L*a,iv(-r('.175'),r('.175')))
 v=pi*(pi*t).tan()*a
 z=cap(t-iv(lo(v).min(R(0)),hi(v).max(R(0))),iv(lo(t).min(R(0)),hi(t).max(R(0))))
 var=iv(lo(z**2).max(R(0)),hi(abs(t))**2+pi**2*hi(a)**2)
 p=r('.25')-a-var
 assert p>0,(d,L,t,z,a,var,p)
 def bound(t):return iv((r('.5')+lo(t))/(hi(d)*hi(p)),(r('.5')+hi(t))/(lo(d)*lo(p)))
 return bound(-z),bound(z)
def squeeze(d,i,s,nxt):
 def check(x,up):
  E,H=(hi,lo) if up else (lo,hi)
  l=E(s.l[i])
  assert x>r('4.91') and l>r('-.56')
  if l>r('.175')*x*x:return not up
  if not abs(l)<r('.176')*x*x:return False
  k=E(s.k[i])
  b=E(s.r[i+1] if i+1<s.n else s.alpha)
  z=x/2-k
  a=H(s.u[i])+x/2+k
  assert z+b>0
  v=E(s.mult[i][0])*point(x,l)[1]-r('.08')*(z-mean(a,z+b))-H(nxt)
  return v<0 if up else v>0
 a,b=lo(d),hi(d)
 for up in [False,True]:
  p,t=(b,a) if up else (a,b)
  for j in range(5):
   x=(p+t)/2
   if check(x,up):p=x
   else:t=x
  if up:b=p
  else:a=p
 return iv(a,b)
COMPACT=[[(.984,1.057),(.942,1.051),(.949,1.054)],[(.980,1.065),(.923,1.053),(.953,1.066)],[(.980,1.046),(.942,1.037),(.969,1.047)],[(.981,1.039),(.947,1.031),(.976,1.039)]]
COEF=COMPACT[:3]+[[(.87,1.16),(.87,1.11),(.94,1.08)]]
COEF=[[(r(a),r(b)) for a,b in row] for row in COEF]

class chain:
 def __init__(self,n,beta):
  self.n=n;self.beta=beta
  idx=[0,1,2,3] if n==4 else [0,1,3]
  def init(x):return [iv(*x[i]) for i in idx]
  self.t=init([(-r('.96'),r('7.54')),(r('5.2'),15),(r('10.25'),r('19.35')),(r('15.35'),r('27.66'))])
  self.d=init([(r('5.69'),r('7.68')),(r('4.92'),r('8.42')),(r('4.92'),r('8.42')),(r('5.27'),r('8.98'))])
  self.r=init([(r('2.37'),r('4.21')),(r('2.21'),r('4.36')),(r('2.58'),r('4.32')),(r('2.57'),r('4.58'))])
  self.c=init([(r('2.37'),r('4.21')),(r('1.90'),r('4.54')),(r('1.90'),r('4.54')),(r('2.08'),r('4.81'))])
  self.l=init([(-r('.554'),r('2.202')),(r('.765'),r('4.384')),(r('1.747'),r('5.765')),(r('2.70'),r('8.518'))])
  self.u=[beta]+init([(r('2.68'),r('7.68')) if n==4 else (r('7.32'),r('11.02')),(r('7.32'),r('19.09')),(r('12.42'),r('23.44')),(r('17.85'),r('32.06'))])
  self.k=[pm(r('.92'))]*n
  self.F=[iv(0,5)]*n
  self.L=[iv(0,r('.211'))]*n+[R(0)]
  self.E=[iv(0,r('.21'))]*(n+1)
  self.R=[iv(0,r('.211'))]*n
  self.mult=[[iv(*y) for y in COEF[i]] for i in idx]
  self.s=[iv(r('.0203'),r('.039675'))]*n+[iv(0,r('.04330'))]
  self.v=[iv(0,r('.000122'))]*n+[iv(0,r('.02460'))]
  self.alpha=iv(r('2.65'),r('4.61'))
  self.T=iv(-r('.0031'),r('.0144'))
 def geom(self):
  for i in range(self.n):
   self.u[i+1]=cap(self.u[i+1],self.u[i]+self.d[i])
   self.r[i]=cap(self.r[i],(self.d[i]/2+self.k[i]),(self.t[i]-self.u[i]))
   self.c[i]=cap(self.c[i],(self.d[i]/2-self.k[i]),(self.u[i+1]-self.t[i]))
   self.d[i]=cap(self.d[i],self.r[i]+self.c[i])
   self.k[i]=cap(self.k[i],(self.r[i]-self.c[i])/2)
   self.t[i]=cap(self.t[i],(self.u[i]+self.r[i]),(self.u[i+1]-self.c[i]))
  self.alpha=cap(self.alpha,iv(r('20.9'),r('36.26'))-self.u[-1])
  for i in reversed(range(self.n)):
   self.u[i+1]=cap(self.u[i+1],self.t[i]+self.c[i])
   self.u[i]=cap(self.u[i],(self.u[i+1]-self.d[i]),(self.t[i]-self.r[i]))
 def population(self,other):
  a=[-other.t[0],*self.t];b=[*self.t,self.u[-1]+self.alpha]
  H=[cap(x+y,iv(r('4.75'),r('8.77'))) for x,y in zip([other.r[0],*self.c],self.r)]+[cap(self.c[-1]+self.alpha,iv(r('5.12'),r('9.02')))]
  self.g=[src(x,h) for x,h in zip(a,H)]
  self.w=[src(-x,h) for x,h in zip(b,H)]
  for i in range(self.n):
   self.l[i]=cap(self.l[i],ell(self.t[i],H[i],H[i+1]))
  T=lo(self.t[-1]);h=lo(self.c[-1])
  def tail(alpha):
   v=q(T+h+alpha)
   return v/(q(T)-v)
  a=hi(tail(r('4.209')).min(r('.00667')));b=hi(tail(lo(self.alpha)).min(r('.028')))
  self.T=cap(self.T,iv(-r('.08')*(a*r('5.60')).max(b*r('.8')),r('.08')*r('6.35')*a.max(b)))
  for i,(l,u,c,d) in enumerate([(-r('.019'),r('.039'),r('11.88'),r('.000047')),(-r('.053'),r('.031'),r('5.01'),r('.000024')),(-r('.024'),r('.039'),r('1.89'),r('.0000069'))]):
   self.mult[-1][i]=cap(self.mult[-1][i],1+iv(l,u)+pm((a*c).max(b*d)))
  self.v[-1]=cap(self.v[-1],iv(0,max(min(y for x,y in [(r('.00667'),r('.01463')),(r('.001'),r('.00279')),(r('.0006'),r('.00183')),(r('.0003'),r('.001046')),(r('.0001'),r('.000465')),(r('.00003'),r('.000217'))] if a<x or x>r('.00666')),min(y for x,y in [(r('.028'),r('.02459')),(r('.0035'),r('.00564')),(r('.001'),r('.00226')),(r('.0003'),r('.000942')),(r('.0001'),r('.000444')),(r('.00003'),r('.000214'))] if b<x or x>r('.02799')))))
 def iterate(self,other):
  nxt=self.T
  for i in reversed(range(self.n)):
   d,l,k,F=self.d[i],self.l[i],self.k[i],self.F[i]
   tf,lf,rf=self.mult[i]
   g=self.g[i+1];w=self.w[i]
   J=self.v[i+1]-self.v[i]+pm(r('.00016'))+r('.04')*(self.s[i]*w**2-self.s[i+1]*g**2)
   D=J+self.L[i+1]-(self.R[i-1] if i else other.L[0])
   rr,ss=corr(d,l)
   def odds(z,t,m):
    assert z>0 and t>0 and hi(m)>0
    return iv(lo(z)*lo(t)*lo(m).max(r(0))/hi(tf),hi(z)*hi(t)*hi(m)/lo(tf))
   R=odds(ss,rf,r(1));L=odds(rr,lf,(-l).exp())
   B=R-L
   r0=nxt+pm(r('.00018'))
   Y=r0+r('.08')*(d/2-g)
   F=cap(F,r0+r('.08')*(self.c[i]-g))
   assert d+B>0
   F=cap(F,(Y-D/d)/(1+B/d))
   F=cap(F,(Y*d-D)/(d+B))
   d=squeeze(d,i,self,r0)
   self.R[i]=cap(self.R[i],iv(lo(R).max(r(0))*lo(F).max(r(0)),hi(R)*hi(F)))
   self.L[i]=cap(self.L[i],iv(lo(L).max(r(0))*lo(F).max(r(0)),hi(L)*hi(F)))
   self.E[i+1]=cap(self.E[i+1],self.v[i+1]+self.R[i]+self.L[i+1]+pm(r('.00008')))
   self.E[i]=cap(self.E[i],self.v[i]+self.L[i]+(self.R[i-1] if i else other.L[0])+pm(r('.00008')))
   self.c[i]=cap(self.c[i],g+(F-r0)/r('.08'))
   k=cap(k,(D+B*F)/(r('.08')*d))
   k=cap(k,(D+B*Y)/(r('.08')*(d+B)))
   k=cap(k,(D+self.R[i]-self.L[i])/(r('.08')*d))
   k=cap(k,(self.E[i+1]-self.E[i]+J-self.v[i+1]+self.v[i])/(r('.08')*d))
   self.k[i],self.d[i],self.F[i]=k,d,F
   nxt=F*(-l).exp()

 def center(self):
  x=r('7.50')
  if self.n==3:
   i=lo(self.t[0]);j=lo(self.t[1])
   if not i<x<j:return
   v=r('.039675')*(x-i-mean(i,x-i))*(q(i)-q(x))/(q(i)-q(j))
   self.u[1]=cap(self.u[1],iv(x-v,12))
  else:
   i=hi(self.t[0]);j=hi(self.t[1])
   if not i<x<j:return
   v=r('.039675')*mean(x,j-x)*(q(x)-q(j))/(q(i)-q(j))
   self.u[1]=cap(self.u[1],iv(2,x+v))
def run(beta,n,it=22):
 assert n in (3,4)
 x=chain(n,beta);y=chain(4,-beta)
 for i in range(it):
  x.geom();y.geom()
  x.population(y);y.population(x)
  x.iterate(y);y.iterate(x)
  x.center()
  x.u[0]=cap(x.u[0],-y.u[0]);y.u[0]=-x.u[0]
 return x,y
