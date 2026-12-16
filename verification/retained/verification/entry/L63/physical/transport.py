"""Affine-parameter derivatives with all physical corrections held fixed."""
from source import *

class Jet:
 # value and first and second derivatives. Order products with the Jet on the left.
 def __init__(self,u,d=Z,k=Z):self.u,self.d,self.k=u,d,k
 def __add__(self,b):
  if not isinstance(b,Jet):return Jet(self.u+b,self.d,self.k)
  return Jet(self.u+b.u,self.d+b.d,self.k+b.k)
 def __neg__(self):return Jet(-self.u,-self.d,-self.k)
 def __sub__(self,b):return self+(-b)
 def __mul__(self,b):
  if not isinstance(b,Jet):return Jet(self.u*b,self.d*b,self.k*b)
  return Jet(self.u*b.u,self.d*b.u+self.u*b.d,self.k*b.u+2*self.d*b.d+self.u*b.k)
 def __truediv__(self,b):
  if not isinstance(b,Jet):return self*(I/b)
  assert b.u>0
  x=self.u/b.u
  dx=(self.d-x*b.d)/b.u
  return Jet(x,dx,(self.k-x*b.k-2*dx*b.d)/b.u)
 def log(self):
  assert self.u>0
  d=self.d/self.u
  return Jet(self.u.log(),d,self.k/self.u-d*d)
 def exp(self):
  x=self.u.exp()
  return Jet(x,x*self.d,x*(self.k+self.d*self.d))

def panel(x,h):
 # Differentiation via the endpoint density and truncated score.
 assert x.k==0 and h.k==0
 g,w,V,T,_,_=xdata(x.u,h.u)
 B=source(x.u,h.u)[3]
 a=x.d;b=h.d
 y=x.u+h.u
 dg=w*B*b-V*a/25
 dB=-B*(w*a/25+(B+y/25)*b)
 dV=B*(w*w-V)*b-T*a/25
 ddg=(dB*w+B*(b-dg))*b-dV*a/25
 mu=x.u+g
 first=B*b-mu*a/25
 second=dB*b-(dg+a)*a/25
 return Jet(g,dg,ddg),Jet(w,b-dg,-ddg),Jet(Z,first,second)

def statsjet(d,l):
 # Derivatives of the integral I_j with z=(s+ell)/d.
 B=pointint(d.u,l.u)
 raw=precise(d.u,l.u,6)
 A=[B[0]*raw[i]*d.u**i for i in range(7)]
 for i in range(1,5):A[i]=cap(A[i],B[i])
 x=l.d/d.u;y=-d.d/d.u
 def integral(j):
  def p(i):return j*A[i+j-1]-A[i+j+1]
  def q(i):return j*(j-1)*A[i+j-2]-(2*j+1)*A[i+j]+A[i+j+2]
  first=x*p(0)+y*p(1)
  second=x*x*q(0)+2*x*y*q(1)+y*y*q(2)+2*y*first+l.k/d.u*p(0)
  return Jet(A[j],first,second)
 b,u,v=[integral(j) for j in range(3)]
 P=d*d/4
 Q=(P-I)*b-v
 return [Q.log()-P/2+l/2-(2*cp.PI).log()/2,(d*b/2-u)/Q,(d*b/2+u)/Q]

def along(W,sl,S):
 # sl has coordinates d,k and beta'=1 in the common frame
 data=[];rad=[]
 for (d,k,q,h),v,A,o in zip(W,sl,S,[1,-1]):
  D=[Jet(x,y) for x,y in zip(d,v[:A.n])]
  K=[Jet(x,y) for x,y in zip(k,v[A.n:])]
  rgt=[x/2+y for x,y in zip(D,K)]
  lft=[x/2-y for x,y in zip(D,K)]
  Q=[Jet(x,o+sum(v[:i])+rgt[i].d) for i,x in enumerate(q)]
  H=[Jet(x,(lft[i]+rgt[i+1]).d if i+1<A.n else lft[i].d) for i,x in enumerate(h[1:])]
  data.append([D,K,Q,H,Jet(h[0])])
  rad.append(rgt[0].d)
 for e in data:e[3].insert(0,Jet(e[4].u,sum(rad)))
 blocks=[]
 for (D,K,Q,H,_),other,A in zip(data,data[::-1],S):
  g,w,m=zip(*[panel(x,h) for x,h in zip([-other[2][0]]+Q,H)])
  n=A.n
  N=Jet(A.T)
  forces=[]
  inner=[];outer=[]
  for i in reversed(range(n)):
   d=D[i];k=K[i]
   l=m[i]-m[i+1]
   l.u=geo.ell(Q[i].u,H[i].u,H[i+1].u)
   point,U,V=statsjet(d,l)
   tau,lft,rgt=A.corr[i]
   F=(d/2-k-g[i+1])*r(.08)+N+pm(r('2e-7'))
   forces.insert(0,point+tau.log()-F.log())
   N=F*(-l).exp()
   inner.insert(0,N*U*(lft/tau))
   outer.insert(0,F*V*(rgt/tau))
  blocks.append([forces,inner+[Jet(Z)],outer,g,w])
 ans=[]
 for (D,K,Q,H,_),A,(forces,inner,outer,g,w),other in zip(data,S,blocks,blocks[::-1]):
  ans+=forces
  e=[x+y+z for x,y,z in zip([other[1][0]]+outer,inner,A.v)]
  for i in range(A.n):
   ans+=[D[i]*K[i]*r(.08)+e[i]-e[i+1]-(w[i]*w[i]*A.cols[i][1]-g[i+1]*g[i+1]*A.cols[i+1][0])*r(.04)]
 return ans
