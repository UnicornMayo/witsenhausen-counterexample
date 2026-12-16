"""Gaussian panels in physical source rank, including the signed moment lift."""
from derivatives import *
import spacing26 as geo
import crossing26 as crossing
from types import SimpleNamespace

def mass(x,y):return cp.Q(x/5)-cp.Q(y/5)
def density(x):return cp.phi(x/5)/5
def left(x,L):return density(x)/mass(x,x+L)
def right(x,L):return density(x+L)/mass(x,x+L)
def source(x,L):
 a,b,c,d=lo(x),hi(x),lo(L),hi(L)
 assert c>0
 g=geo.src(x,L)
 w=iv(c-geo.mean(a,c),d-geo.mean(b,d))
 return g,w,iv(left(a,d),left(b,c)),iv(right(b,d),right(a,c))
def moment(x,h):return cp.shaped(x,x+h)

def variance(x,L):
 # Fixed-length variance is maximal at the midpoint nearest zero.
 a,b=lo(x),hi(x)
 c,d=lo(L),hi(L)
 v=moment(a.max(-d/2).min(b),d)[2]
 w=moment(a,c)[2].min(moment(b,c)[2])
 return iv(w,v)

def xdata(x,L):
 g,w,l,u=source(x,L)
 a,b,c,d=lo(x),hi(x),lo(L),hi(L)
 assert min(lo(mass(z,z+c)) for z in (a,b))>r('8e-9')
 v=variance(x,L)
 e=(b-a)**2/5000
 A=moment(a,d);B=moment(b,d)
 v0=hi(v)
 def top(j,k):
  assert k*v0*e<1
  return hi(A[j].max(B[j])/(1-k*v0*e))
 F=top(4,5);six=top(6,19)
 low=moment(a,c)[4].min(moment(b,c)[4])-e*(d*d*F+12*v0**3)
 f=iv(low.max(R(0)),F)
 y0=moment(x.mid(),L.mid())[3]
 y=pm((v0*F).sqrt())
 for z in range(3):
  y=cap(y,y0+pm(x.rad())*(3*v*v-f)/25+pm(L.rad())*(w**3-3*v*w-y)*u)
 return g,w,v,y,f,six

def rough(X,L):
 g,w,v,t,f,k=X
 h=hi(L)
 a=hi(h*h*v).min(r('.00942'))
 b=hi(h**4*f);c=hi(h**6*k)
 return [cap(iv(-h*hi(g),h*hi(w)),pm(s)),iv(0,a),pm((a*b).sqrt()),iv(0,b),pm((b*c).sqrt()),c]

def initial(B,n,S):
 assert all(r('6.07')<d<r('8.2') for arm in S for d in arm.d)
 assert all(r('-.555')<l<r('8') for arm in S for l in arm.l)
 assert all(arm.d[-1]>r('6.6') and arm.l[-1]>r('0') for arm in S)
 for A in S:
  A.q=A.t;A.f=A.F;A.corr=A.mult
  A.cols=[(x,x) for x in A.s]
  A.ac=[iv(4.75,8.77)]*A.n+[iv(5.12,9.02)]
  A.end=iv(20.90,36.26)
  adapt(A)
 for _ in range(2):update(S)
 return S

def update(S):
 for A in S:
  A.geom()
  A.end=cap(A.end,A.u[-1]+A.alpha)
  A.alpha=cap(A.alpha,A.end-A.u[-1])
  A.u[-1]=cap(A.u[-1],A.end-A.alpha)
 S[0].u[0]=cap(S[0].u[0],-S[1].u[0])
 S[1].u[0]=-S[0].u[0]
 for A,B in zip(S,S[::-1]):
  lengths=[A.r[0]+B.r[0]]+[a+b for a,b in zip(A.c,A.r[1:]+[A.alpha])]
  A.ac=check_vec(A.ac,lengths)
  A.g=[geo.src(x,h) for x,h in zip([-B.t[0]]+A.t,A.ac)]
  for i in range(A.n):
   A.l[i]=cap(A.l[i],geo.ell(A.t[i],A.ac[i],A.ac[i+1]))
  adapt(A)

def force(S):
 for A in S:
  F=A.T
  for i in reversed(range(A.n)):
   entry=stats(A.d[i],A.l[i])
   term=r(.08)*(A.c[i]-A.g[i+1])+F+pm(r(2e-7))
   A.f[i]=cap(A.f[i],term,entry[0][0].exp()*A.corr[i][0])
   F=A.f[i]*(-A.l[i]).exp()
  cf=A.corr[-1]
  q=entry if A.n==1 else stats(A.d[-1],A.l[-1])
  d=A.d[-1]
  m=precise(d,A.l[-1],2)
  den=r('.25')-1/(d*d)-m[2]
  assert den>0
  ratio=cap(q[2][0],(half+m[1])/d/den)
  price=hi(ratio*cf[2]/cf[0]*A.f[-1]+A.v[-1]+r(1e-7))
  A.price=hi(price.min(r(.21)))
  x=crossing.bound(lo(A.t[-1]),lo(A.c[-1]),A.price)
  A.alpha=cap(A.alpha,iv(lo(x),4.61))

def profile(S,old):
 A,B=S
 n=A.n+B.n
 d=B.d[::-1]+A.d;l=[-x for x in B.l[::-1]]+A.l
 slope=B.s[::-1]+A.s[1:]
 length=B.ac[::-1]+A.ac[1:]
 cuts=[-x for x in B.t[::-1]]+A.t
 assert all(abs(x)<r(36.3) for x in [-B.end]+cuts+[A.end])
 x,y,v,t,f,k=xdata(B.t[-1],length[0])
 X=[(y,x,v,-t,f,k)]+[xdata(x,L) for x,L in zip(cuts,length[1:])]
 M=[rough(x,L) for x,L in zip(X,slope)]
 if old:
  M=[check_vec(a[:5],b[:5])+[hi(a[5].min(b[5]))] for a,b in zip(M,old)]
 return SimpleNamespace(S=M,n=n,L=slope,X=X,d=d,l=l,sides=S,L0=[(B.a,B.b),(A.a,A.b)])

from math import comb
report={'evaluations':0,'denominator':R(1),'secant':R(1)}
def extrema(key,v):
    report[key]=lo(report[key].min(lo(v)))

def lift(X,L,m,D):
    left,right,v,t,f,k=X
    c=r('.08')
    K=D[1]
    y=m[0]; M=[I,Z,v,t,f]
    assert K>0 and hi(L)>0 and left>0 and right>0 and len(D)==7,(K,L,left,right,len(D))
    report['evaluations']+=1
    s=c/K
    H=P([Z,I]+[a/K for a in D[2:]])
    # Universal change of coordinates. Invert each homogeneous power through degree four.
    W=[H**i for i in range(5)]
    a,b,g=H[2],H[3],H[4]
    inv=[None,[Z,I,-a,2*a*a-b,5*a*b-5*a**3-g],
              [Z,Z,I,-2*a,5*a*a-2*b],[Z,Z,Z,I,-3*a],[Z,Z,Z,Z,I]]
    # E[(u+s(X-mean))^j] as a polynomial in u.
    V=[P([comb(j,k)*M[j-k]*s**(j-k) for k in range(j+1)]) for j in range(5)]
    def invert(j):
        coef=inv[j]
        rhs=sum((V[p]*coef[p] for p in range(j,5)),P([0]))
        E=sum((W[p]*coef[p] for p in range(j,5)),P([0])).coeffs()
        # Powers below five cancel exactly. Last coefficient may depend on y.
        delta=E[5]*m[4]+P(E[6:])(y)*iv(0,m[5])
        return rhs,delta
    B=P(H.coeffs()[6:])(y)*iv(0,m[5])+sum(H[i]*m[i-1] for i in range(2,6))
    T,err=invert(1)
    den=P(T.coeffs()[1:])(B)
    extrema('denominator',den)
    assert den>0
    u=cap(B,(err-T[0])/den)
    U=[None,Z]
    for j in (2,3,4):
        T,err=invert(j)
        U.append(cap(m[j-1],T(u)-err))
    U[4]=cap(U[4],iv(lo(U[2]).max(Z)**2,hi(m[3])))
    U.append(cap(m[4],pm((hi(U[4])*hi(m[5])).sqrt())))
    b=K*u
    def trace(o,h):
        A=c+o*b/h
        z=iv(0,hi(L))
        # P(z)=o H(o h z)/h for the unnormalized H.
        z0=(A/K).mid()
        G=[Z]+[a*(o*h)**(i-1) for i,a in enumerate(D[1:],1)]
        # polynomial divided difference. Freeze a possible last coefficient at the true trace.
        p=G[-1]
        deriv=Z
        for a in reversed(G[:-1]):
            deriv=p+z*deriv
            p=a+z0*p
        extrema('secant',deriv)
        assert deriv>0
        z=cap(z,z0+(A-p)/deriv)
        x=cap(y,o*h*z)
        q=P([a/(i+1) for i,a in enumerate(D[2:],2)])
        gain=A**2/(2*K)-K*(z-A/K)**2/2-z**2*x*q(x)
        return x,cap(25*gain,L)
    a,l=trace(-1,left);b0,g=trace(1,right)
    return [cap(y,iv(lo(a),hi(b0)))]+U[2:6]+[m[5]],(l,g)

def refresh(S,old):
 C=profile(S,old)
 results=[lift(x,L,m,deriv(C,i)) for i,(x,L,m) in enumerate(zip(C.X,C.L,C.S))]
 M=[v[0] for v in results]
 for j,A in enumerate(S):
  o=(-1)**j
  labels=[4+o*k for k in range(A.n+1)]
  V=[M[k] if o==1 else flip(M[k]) for k in labels]
  for i,k in enumerate(labels):
   A.cols[i]=check_vec(A.cols[i],results[k][1][::o])
   if i<A.n:
    v=hi(V[i][1])
    A.v[i]=cap(A.v[i],iv(0,v*v*(v+s*s).exp()))
    cp0=pair(A.d[i],A.l[i],V[i],V[i+1])
    if i+1==A.n:cp0=[a+pm(b) for a,b in zip(cp0,A.fe)]
    A.corr[i]=check_vec(A.corr[i],cp0)
 return M
