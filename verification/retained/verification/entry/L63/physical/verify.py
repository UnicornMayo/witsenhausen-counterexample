"""Ordinary-law enclosure for the physical populations and affine comparison."""
from secants import *

def locate(S,V):
 A,B=S
 A.center()
 A.u[0]=cap(A.u[0],A.u[1]-A.d[0],-B.u[0])
 if A.n==3:
  A.u[0]=cap(A.u[0],iv(-2,(hi(B.d[0])-lo(V[4][0])-lo(V[3][0]))/2))
 else:A.u[0]=cap(A.u[0],iv(-hi(V[4][0]),2))
 B.u[0]=-A.u[0]
 return A.u[0]

def rounded(x):
 if isinstance(x,(tuple,list)):return [rounded(z) for z in x]
 return [int(lo(x*10**9).floor().unique_fmpz()),int(hi(x*10**9).ceil().unique_fmpz())]

def export(S,p,ramp,V):
 rows=[]
 for j,(A,pr) in enumerate(zip(S,p)):
  o=(-1)**j
  def sites(t):
   d,k,Q,L=ramp(t)[j]
   return Q,[o*t+sum(d[:i]) for i in range(A.n+1)]
  X,U=sites(Z);Y,T0=sites(I)
  m=[V[4+i] if j==0 else flip(V[4-i]) for i in range(A.n+1)]
  rows.append([X,[y-x for x,y in zip(X,Y)],U,[y-x for x,y in zip(U,T0)],pr,
         A.d,A.k,A.l,A.t,A.u[1:],m,A.cols,A.a,A.b,A.price,A.alpha,A.end])
 return rounded(rows)

def probes(S,V,post=False):
 assert not post
 for j,arm in enumerate(S):
  d=arm.d[-1];l=arm.l[-1]
  H=arm.f[-1]
  c=arm.corr[-1]
  ratio=stats(d,l)[2][0]*c[2]/c[0]
  raw=precise(d,l,2)
  rho=cap(ratio,(half+raw[1])/d/(R(1)/4-1/(d*d)-raw[2])*c[2]/c[0])
  sigma=arm.cols[-1][1]
  print("before separation",(-1)**j,rounded([H,rho,sigma,arm.v[-1],arm.price]),flush=True)
  assert r('.2151')<H<r('.2165') and r('.3582')<rho<r('.36085')
  assert r('.03105')<sigma<r('.03220') and arm.price<r('.079')
