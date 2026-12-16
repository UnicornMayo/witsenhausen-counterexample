"""Polynomial enclosures and the common outer-step test. Pass 5 for Appendix F."""
from pathlib import Path
from flint import arb as A,arb_poly as Poly,ctx
import sys,hashlib
if not __debug__: raise RuntimeError("Need assertions")
folder=Path(__file__).resolve().parent
from Bounds import load
import Forms as st
ctx.prec=420
root=folder.parents[1]
N=int(sys.argv[1]) if len(sys.argv)>1 else 5
assert 4<=N<=12
Z=Poly([0,1])
L=Poly([1,0,-1])
def upper(v):return A(v).upper()
def lower(v):return A(v).lower()
def nrm(p):return upper(sum(abs(z)for z in p.coeffs()))
def hi(p):return upper(p[0]+nrm(p.right_shift(1)))
def lo(p):return lower(p[0]-nrm(p.right_shift(1)))
def cheb(n):
 v=[Poly([1]),Z]
 for _ in range(2,n+1):v.append(2*Z*v[-1]-v[-2])
 return v
T=cheb(max(20,2*N))
nodes=[(A(i)/N).cos_pi() for i in range(N+1)]
def interpolate(values):
 return Poly.interpolate(nodes,values)
def chord(p):
 # Divide p−interpolant by 1−t², keeping just the quotient.
 d=list(p.coeffs())
 for i in range(len(d)-1,1,-1):
  d[i-2]+=d[i]
 return Poly([-z for z in d[2:]])
def absdiv(p):return nrm(chord(p))
def truncate(p,r):
 if p.degree()<=N:return p,upper(r)
 q=chord(p)
 for j in range(q.degree(),N-2,-1):
  c=q[j]/2**(j-1)
  q=q-c*T[j]
  r+=abs(c)
 e=(p(-1)+p(1))/2;f=(p(1)-p(-1))/2
 return Poly([e,f])+L*q.truncate(N-1),upper(r)
def value(x):return x if isinstance(x,V) else V([x])
class V:
 # Exact quantity f, polynomial p, |f-p|≤r(1−t²)
 def __init__(self,p=(),r=0):
  p=p if isinstance(p,Poly) else Poly(list(p))
  self.p,self.r=truncate(p,r)
 def __add__(self,x):
  x=value(x);return V(self.p+x.p,self.r+x.r)
 __radd__=__add__
 def __neg__(self):return V(-self.p,self.r)
 def __sub__(self,x):return self+(-value(x))
 def __rsub__(self,x):return -self+x
 def __mul__(self,x):
  x=value(x)
  return V(self.p*x.p,self.r*(nrm(x.p)+x.r)+x.r*nrm(self.p))
 __rmul__=__mul__
 def __truediv__(self,x):
  return self*x.inv() if isinstance(x,V) else self*(1/A(x))
 def __rtruediv__(self,x):return self.inv()*x
 def min(self):return lower(lo(self.p)-self.r)
 def inv(self):
  p=self.p;b=self.min();assert b>0,b
  q=interpolate([1/p(z) for z in nodes])
  return V(q,(absdiv(1-p*q)+self.r*nrm(q))/b)
 def sqrt(self):
  p=self.p;b=self.min();assert b>0,b
  q=interpolate([p(z).sqrt()for z in nodes]);assert lo(q)>0
  return V(q,(absdiv(q*q-p)+self.r)/(b.sqrt()+lo(q)))
 def log(self):
  p=self.p;b=self.min();assert b>0,b
  q=interpolate([p(z).log()for z in nodes])
  return V(q,(nrm(q.derivative()*p-p.derivative())+self.r)/b)
 def exp(self):
  p=self.p
  q=interpolate([p(z).exp() for z in nodes])
  return V(q,nrm(q.derivative()-p.derivative()*q)*(hi(p)-lo(p)).exp()+self.r*(hi(p)+self.r).exp())
 def at(self,t):return self.p(A(t))+A(0,self.r*(1-A(t)*A(t)))
st.S=V;st.series=value
def data(short,sign):
 W=(Z+1)*(A(sign)/2)
 if short:
  data=st.get(root/'verification/entry/price70/basis.json','16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9')['coarse']
  assert len(data)==21 and all(len(row)==92 for row in data)
  for j,row in enumerate(data):
   assert all(row[i]==(-1)**(j+1)*row[9-i] for i in range(10))
   assert all(row[10+9*i+k]==(-1)**(j+k+1)*row[10+9*(8-i)+k]for i in range(9)for k in range(9))
  T0=cheb(20);U=[z(W*(A(169)/190)) for z in T0]
  v=[sum((g*r for g,r in zip(U,col)),Poly([]))*(A(1)/10**14) for col in zip(*data)]
  return v[:10],[v[10+9*i:19+9*i] for i in range(9)],T0[:9]
 q,v,c,w,_=load(root)
 X=[Poly([A(y),A('.060')*A(z)])(W)for y,z in zip(q,v)]
 C=[[Poly([A(y),A('.060')*A(z)])(W)for y,z in zip(c0,w0)]for c0,w0 in zip(c,w)]
 v=[Poly([1]),Z]
 for k in range(2,19):v.append(((2*k-1)*Z*v[k-1]-(k-1)*v[k-2])*(A(1)/k))
 return X,C,v
def moments(a,b,basis):
 assert b>0
 u=a/(2*b.sqrt())
 J=[A.pi().sqrt()/(2*b.sqrt())*(u*u).exp()*((b.sqrt()+u).erf()-(u-b.sqrt()).erf())]
 for k in range(len(basis)-1):
  J.append(((k*J[k-1] if k else 0)-a*J[k]-(-a-b).exp()+(-1)**k*(a-b).exp())/(2*b))
 return [sum(z*m for z,m in zip(p.coeffs(),J))for p in basis]
def panel(l,r,row,basis):
 # Retain exact inputs for the node moments, then compress all records.
 half=(r-l)*A('.5');mid=(r+l)*A('.5')
 h=V(half); y=V(mid); F=y*h/25; G=h*h/50
 assert len(row)==len(basis)
 vals=[moments(mid(t)*half(t)/25,half(t)**2/50,basis) for t in nodes]
 # Positive Taylor majorant for the error in interpolating a moment.
 a=half*mid*A(".04"); b=half*half*A(".02")
 D=max(a.degree(),b.degree())
 q=[A(0)]+[abs(a[j])+abs(b[j])for j in range(1,D+1)]
 mass=moments(a[0],b[0],[basis[0]])[0]
 bound=sum(j*u for j,u in enumerate(q))*sum(q).exp()
 v=[A(1)]
 for j in range(1,N+1):
    v.append(sum(k*(q[k] if k<=D else A(0))*v[j-k]for k in range(1,j+1))/j)
    bound-=j*v[j]
 rem=mass*bound/2
 assert rem>=0
 integral=[V(interpolate(list(z)),rem)for z in zip(*vals)]
 row=[V(z)for z in row]
 z=integral[0];a1=integral[1]/z
 action=row[0]+sum(v*w for v,w in zip(row[1:],integral[1:]))/z
 logZ=h.log()+z.log()
 mass=logZ-y*y/50
 trL=sum((-1)**j*w for j,w in enumerate(row))
 return dict(a1=a1,h=h,mu=action,left=trL,right=sum(row),mass=mass,facL=F-G-logZ,facR=-F-G-logZ)
def blocks(short,sign,eps='.018',dd='.0001',s0='.004 .052 2.8 .11 1.02 .012'):
 X,C,basis=data(short,sign)
 P=[panel(X[i],X[i+1],C[i],basis)for i in range(len(C))]
 E=[st.edge(P[i],P[i+1],V(X[i+1])) for i in range(len(P)-1)]
 i=len(P)//2
 c=st.par(*s0.split()[:5])
 def charge(M,terms):
    for j,k,u in terms:
        M[j][k]+=u*A(s0.split()[5]);M[k][j]+=u*A(s0.split()[5])
    for j in range(len(M)):M[j][j]-=A(dd)
    return M
 for j in range(i+2,len(P)-1):
    M=st.crossing(P[j],P[j+1],E[j],c,c,eps)
    yield charge(M,[(2,3,1),(0,4,1),(1,4,1)])

def margins(M):
 n=len(M)
 def mat(f):return [[f(v)for v in row] for row in M]
 D=mat(lambda x:4*(nrm(chord(x.p).right_shift(1))+x.r))
 # B_* deducts an additional four percent of the sum of endpoint matrices.
 B=mat(lambda x:4*x.p[0]-A("1.04")*(x.p(-1)+x.p(1)))
 for i in range(n):B[i][i]-=sum(D[i])
 return [st.pivot(P)for P in (mat(lambda x:x.p(-1)),mat(lambda x:x.p(1)),B)]
def run():
 print('Interpolation degree',N,'precision',ctx.prec)
 for short in [True,False]:
    rows=[margins(M)for sign in [1,-1]for M in blocks(short,sign)]
    assert len(rows)==(4 if short else 8)
    least=[min(row[k].lower()for row in rows)for k in range(3)]
    print('Short' if short else 'Long','anchor, endpoint, strengthened interior pivots',*(v.str(12) for v in least))
    limits=('.00278','.00055','.00355') if short else ('.00278','.00277','.00533')
    assert all(v>A(c) for v,c in zip(least,limits))
 print('PASS both phase signs and all outer steps, reserve .018 plus .0001 in local coordinates.')
if __name__=='__main__':run()
