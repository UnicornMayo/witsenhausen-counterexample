"""Local predictions from the contact equations. No external numerical inputs."""
from transport import *
from copy import copy

class Auxiliary(Exception):pass
def predictor(B,S):
 # Approximate Newton steps on midpoints are choices only. Recheck everything on intervals.
 x=B.mid()
 point=[]
 y=[]
 for q in S:
  p=copy(q)
  p.cols=[[v.mid() for v in row] for row in q.cols]
  p.corr=[[v.mid() for v in row] for row in q.corr]
  p.v=[v.mid() for v in q.v]
  p.T=q.T.mid()
  p.alpha=q.alpha.mid()
  point.append(p)
  y.extend(u.mid() for u in q.d+q.k)
 n=len(y)
 for it in range(3):
  f,J,_=evaluate(x,direct(x,y,point),point)
  M=Mat([[J[i,j].mid() for j in range(n)] for i in range(n)]).inv()
  if it<2:
   step=vector(M*column([f[i,0].mid() for i in range(n)]))
   y=[(a-b).mid() for a,b in zip(y,step)]
  else:
   slope=vector(-M*column([J[i,n].mid() for i in range(n)]))
   return y,[a.mid() for a in slope]

def column(v):return Mat([[x] for x in v])
def vector(v):return [v[i,0] for i in range(v.nrows())]
def row(v):return Mat([v])
def stack(rows):return Mat([[a[0,j] for j in range(a.ncols())] for a in rows])
def grad(M):return Mat([[M[i,j] for j in range(M.nrows())] for i in range(M.nrows())])
def scatter(z,S):return [z[:2*S[0].n],z[2*S[0].n:]]

def direct(B,z,S):
 data=[];radii=[]
 for o,y,A in zip((1,-1),scatter(z,S),S):
  n=A.n
  d,k=y[:n],y[n:]
  x=o*B
  Q=[];L=[]
  for i in range(n):
   right=d[i]/2+k[i]
   if i:L.append(d[i-1]/2-k[i-1]+right)
   else:radii.append(right)
   Q.append(x+right)
   x+=d[i]
  data.append([d,k,Q,L+[d[-1]/2-k[-1]+A.alpha]])
 for Y in data:Y[3].insert(0,sum(radii))
 return data

def evaluate(*args,**kw):
 try:return _evaluate(*args,**kw)
 except Out as err:raise Auxiliary("invalid auxiliary intersection") from err

def _evaluate(B,Y,S,eta=None,dirn=None,nuisance=False):
 # Extra column is the derivative in the common parameter B.
 N=2*sum(a.n for a in S)
 e=[row([int(i==j) for j in range(N+1)]) for i in range(N+1)]
 if dirn is not None:e=[row([s]) for s in dirn]
 base=[0,2*S[0].n]
 if nuisance:
  assert dirn is None and eta is not None
  m=N//2
  # Coordinates delta (includes T on last edge), log(tau), log(b/tau), log(h/tau),
  # both gain coefficients, v+epsilon in physical order, two terminal lengths.
  ncol=7*m+3
  eye=[row([int(i==j) for j in range(ncol)]) for i in range(ncol)]
  e=[eye[0]*0 for i in range(N+1)]
 R0=[e[i]*half+e[i+A.n] for i,A in zip(base,S)]
 blocks=[];forces=[]
 for sign,offset,A,(d,k,Q,L) in zip((1,-1),base,S,Y):
  n=A.n
  D=e[offset:offset+n]
  K=e[offset+n:offset+2*n]
  Rg=[x*half+y for x,y in zip(D,K)]
  Cg=[x*half-y for x,y in zip(D,K)]
  Qg=[e[-1]*sign+sum(D[:i],Rg[i]) for i in range(n)]
  Lg=[R0[0]+R0[1]]+[Cg[i-1]+Rg[i] for i in range(1,n)]+[Cg[-1]]
  v=1 if sign==1 else 0
  if nuisance:Lg[-1]=Lg[-1]+eye[7*m+1+(1-v)]
  starts=[-Y[v][2][0]]+Q
  Xg=[-(e[-1]*(-sign)+R0[v])]+Qg
  g=[];w=[];left_h=[];right_h=[]
  for x,h,p,t in zip(starts,L,Xg,Lg):
   z,y,l,b=source(x,h)
   dg=t*cap(y*b,iv(0,1))-p*(variance(x,h)/25)
   g.append((z,dg));w.append((y,t-dg))
   left_h.append(l);right_h.append(b)
  F=A.T;F1=e[0]*0
  Lp=[None]*n+[(Z,e[0]*0)]
  Rp=[None]*n
  force=[];value=[]
  for i in reversed(range(n)):
   ell=geo.ell(Q[i],L[i],L[i+1])
   log_grad=Qg[i]*((w[i][0]+g[i+1][0])/25)+Lg[i]*left_h[i]-Lg[i+1]*right_h[i+1]
   scale=(-ell).exp()
   point,inner,outer=stats(d[i],ell)
   tau,jump0,jump1=A.corr[i]
   def resp(t):
    return t[0],D[i]*t[1]+log_grad*t[2]
   v0,g0=resp(point);v1,g1=resp(inner);v2,g2=resp(outer)
   H=F+r(.08)*(d[i]/2-k[i]-g[i+1][0])+pm(r('2e-7'))
   Hg=F1+(Cg[i]-g[i+1][1])*r(.08)
   if nuisance:
    j=offset//2+i
    Hg=Hg+eye[j]
    g0=g0+eye[m+j]
    g1=g1+eye[2*m+j]*v1
    g2=g2+eye[3*m+j]*v2
   value.insert(0,H)
   if eta is None:
    assert H>0,(i,H,d,k,B)
    force.insert(0,(v0+tau.log()-H.log(),g0-Hg*(1/H)))
   else:force.insert(0,(Z,g0-Hg*eta[offset+i]))
   F=H*scale;F1=(Hg-log_grad*H)*scale
   Lp[i]=(F*v1*(jump0/tau),(F1*v1+g1*F)*(jump0/tau))
   Rp[i]=(H*v2*(jump1/tau),(Hg*v2+g2*H)*(jump1/tau))
  blocks.append((g,w,Lp,Rp,D,K,force));forces+=value
 result=[]
 for j,((d,k,Q,L),A,(g,w,Lp,Rp,D,K,force)) in enumerate(zip(Y,S,blocks)):
  result+=force
  incoming=[blocks[1-j][2][0]]+Rp
  E=[a[0]+b[0]+v+pm(r('1e-7')) for a,b,v in zip(incoming,Lp,A.v)]
  de=[a[1]+b[1] for a,b in zip(incoming,Lp)]
  for i in range(A.n):
   t,y=w[i];z,h=g[i+1]
   p=A.cols[i][1];b=A.cols[i+1][0]
   val=r(.08)*d[i]*k[i]+E[i]-E[i+1]-r(.04)*(p*t**2-b*z**2)
   row0=de[i]-de[i+1]+(D[i]*k[i]+K[i]*d[i]-y*(p*t)+h*(b*z))*r(.08)
   if nuisance:
    ind=base[j]//2+i
    sg=1-2*j
    row0+=eye[6*m+4+sg*i]-eye[6*m+4+sg*(i+1)]
    row0+=(eye[5*m+ind]*(z*z)-eye[4*m+ind]*(t*t))*r('.04')
   result.append((val,row0))
 return column([x[0] for x in result]),stack([x[1] for x in result]),forces

def mix(X,Y,a,b):
 def interval(x,y):return iv((1-a)*x+a*y,(1-b)*x+b*y)
 return [[[interval(x,y) for x,y in zip(G,H)] for G,H in zip(D,E)] for D,E in zip(X,Y)]

def secant(B,S,steps,previous):
 a=lo(B);b=hi(B);mid=B.mid()
 start,slope=predictor(B,S)
 def ramp(t):return [x+h*(t-mid) for x,h in zip(start,slope)]
 N=len(start)
 eye=Mat([[int(i==j) for j in range(N)] for i in range(N)])
 W=direct(B,ramp(B),S)
 _,J,_=evaluate(mid,direct(mid,ramp(mid),S),S)
 inverse=Mat([[J[i,j].mid() for j in range(N)] for i in range(N)]).inv()
 C=Mat([[inverse[i,j].mid() for j in range(N)] for i in range(N)])
 # Enclose the full residual along the affine predictor, with nuisance parameters frozen.
 ref,_,_=evaluate(mid,direct(mid,ramp(mid),S),S)
 _,fdot,fp=evaluate(B,W,S,dirn=slope+[I])
 sl=scatter(slope,S)
 try:second=column([j.k for j in along(W,sl,S)])
 except Out as err:raise Auxiliary("invalid directional intersection") from err
 _,fst,_=evaluate(mid,direct(mid,ramp(mid),S),S,dirn=slope+[I])
 def dual(A):
  x=-A*ref
  try:return column(check_vec(vector(x-A*fdot*pm(B.rad())),vector(x-A*fst*pm(B.rad())-A*second*iv(0,hi(B.rad()**2)/2))))
  except Out as err:raise Auxiliary("residual bounds disjoint") from err
 res=dual(C)
 # Positive pressures are needed only at the predictor and the physical solution.
 fq=[x for A in S for x in A.f]
 assert all(x>0 for x in fp+fq)
 eta=[iv(2/(hi(x)+hi(y)),1/(lo(x)*lo(y)).sqrt()) for x,y in zip(fp,fq)]
 aux=eta[:S[0].n]+[None]*S[0].n+eta[S[0].n:]+[None]*S[1].n
 Y=[[A.d[:],A.k[:],A.t[:],A.ac[:]] for A in S]
 M=Mat([j for u,A in zip((0,2*S[0].n),S)
        for j in ([[int(u<=v<u+i)+(half if v==u+i else Z)+int(v==u+A.n+i) for v in range(N)] for i in range(A.n)]
                 +[[int(u<=v<=u+i) for v in range(N)] for i in range(A.n)])])
 z=[v-y for v,y in zip([x for side in Y for block in side[:2] for x in block],ramp(B))]
 if previous:
  prior,center,tangent=previous
  z=check_vec(z,[v+(c-x)+(h-g)*(B-mid) for v,c,x,h,g in zip(prior,center,start,tangent,slope)])
 MC=M*C
 pull=dual(MC)
 for _ in range(steps):
  _,A,_=evaluate(B,mix(W,Y,Z,I),S,aux)
  J=eye-C*grad(A)
  projection=vector(pull+(M-MC*grad(A))*column(z))
  z=check_vec(z,vector(res+J*column(z)))
  for A,band,pred,t,q in zip(S,Y,W,scatter(z,S),scatter(projection,S)):
   n=A.n
   for i in range(n):
    band[0][i]=cap(band[0][i],pred[0][i]+t[i])
    band[1][i]=cap(band[1][i],pred[1][i]+t[n+i])
    band[2][i]=cap(band[2][i],pred[2][i]+q[i])
 for A,(d,k,Q,L),v,w in zip(S,Y,W,scatter(projection,S)):
  A.d=d;A.k=k;A.t=Q;A.q=Q
  for i in range(A.n):
   A.u[i+1]=cap(A.u[i+1],A.u[0]+sum(v[0][:i+1])+w[A.n+i])
 update(S)
 return (z,start,slope),scatter(projection,S),lambda t:direct(t,ramp(t),S)
