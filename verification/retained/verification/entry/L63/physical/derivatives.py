"""Derivative and site measurements."""
from measurements import *
post_launch=False
counts={'deriv':0,'edge':0,'own_ray':0,'pair_ray':0,'raised':0}

def poly_he(x,n=10,absolute=False):
 a=[P([1]),x]
 for j in range(1,n):a.append(x*a[-1]+(1 if absolute else -1)*j*a[-2])
 return a
def arithmetic(d,l,m,n,force,inside,J=7):
 # Own site in the direction of its compact neighbor
 counts["edge"]+=1
 assert r('6.07')<d<r('8.2') and abs(l)<r(8)
 assert all(t[1]<r('.01') and t[5]>0 for t in (m,n))
 u=1/d;u2=u*u
 z=extent(l)
 assert lo(d)**2>2*z
 yy=z/lo(d)+2
 assert yy**4+6*yy*yy+3<lo(d)**4
 eg=(hi(d)/2+z/hi(d)+half).exp()/(1-s)
 X=P([half,1]);Y=P([half,-1])
 def base(a,X,o):
  A=B=C=P([0])
  H=[P([1]),X]
  for j in range(1,J):H.append(X*H[-1]-u2*j*H[-2])
  for j in range(2,J+1):
   mj=a[j-1]*o**j if j<=5 else (pm(hi(a[5])*s**(j-6)) if j%2 else iv(0,hi(a[5])*s**(j-6)))
   mul=mj*d**j/factorial(j)
   A+=mul*H[j]
   B+=mul*j*u2*H[j-1]
   C+=mul*j*(j-1)*u2**2*H[j-2]
  return A,B,C,eg*hi(a[5])*s**(J-5)
 a,b,c,g=base(m,X,1);f,k,q,h=base(n,Y,-1)
 mom=precise(d,l,4*J+22)
 tables=[mom]
 for j in range(1,3):
  v=tables[-1]
  tables.append([((j-half)*v[i]-v[i+1]+u2*i*v[i-1])/j for i in range(len(v)-1)])
 def avg(p):
  if not isinstance(p,list):p=[p]
  z=R(0)
  for j,q in enumerate(p):
   assert q.degree()<len(tables[j])
   z+=sum(q[i]*tables[j][i] for i in range(q.degree()+1))
  return z
 def norm(p):
  z=hi(avg(prod(p,p) if isinstance(p,list) else p*p))
  assert z>=0 and z.is_finite()
  return hi(z.sqrt())
 da=f-a
 dd=g+h
 du=hi(u);dw=hi(u2)
 C=r('.005').exp()
 center=avg([a,da]).mid()
 rdev=norm([a-center,da])+(g*g+h*h).sqrt()
 ac=avg(a).mid()
 adev=norm(a-ac)+g
 assert center>r('-.5') and ac>r('-.5')
 I=X*b-c;O=(1+Y)*k-q
 di=(3*du/2+dw)*g
 do=(5*du/2+dw)*h
 K=poly_he(d*X,9)
 G0=cap(pointint(d,l)[0],iv(cp.PI*(-(z*z+cp.PI**2)/(2*lo(d)**2)).exp(),cp.PI))
 W=iv(hi(d)*(-hi(d)**2/8-hi(l)/2).exp()*lo(G0)/(2*cp.PI).sqrt(),lo(d)*(-lo(d)**2/8-lo(l)/2).exp()*hi(G0)/(2*cp.PI).sqrt())
 den=avg(X*Y-u2)
 assert den>0
 if lo(force)>0:
  w1=iv(lo(force)/hi(d)/hi(den),hi(force)/lo(d)/lo(den))
  if inside:w1=iv(lo(w1)*(-hi(l)).exp(),hi(w1)*(-lo(l)).exp())
  W=cap(W,w1)
 assert W>0
 ans=[]
 for j in range(2,7):
  p=K[j]*(R(1)/factorial(j-1))
  t=K[j-1]*(R(j)*u/factorial(j-1))
  U=Y*p-t
  F=U*da+p*(I-O)+t*(k+b)
  H=(p*I+t*b)*da
  qp=[F+H*(1/(1+ac)),-U*da]
  n1=norm(p);n2=norm(t)
  df=norm(U)*dd+n1*(di+do)+n2*du*dd
  # approximate (p I+t b)*Delta / A
  db=(du*s*(norm(p*X)+du*s*n1+n2))*dd
  dz=C*(norm(p*da)*di+norm(t*da)*du*g)+C/(1+ac)*norm(H)*adev
  val=avg(U)+avg(qp)/(1+center)
  rem=C*(df+db+dz+norm(qp)*rdev/(1+center))
  ans.append(W*(val+pm(rem)))
 return ans,W

def sqmoment(k,h):
 return sum(comb(k,j)**2*factorial(j)*h**(2*(k-j)) for j in range(k+1))
@lru_cache(None)
def own_fee():
 A=[];B=[]
 for j in range(11):
  m=sqmoment(j,2*s);n=sqmoment(j,s);p=(s*s).exp()*m
  A.append(p.sqrt());B.append((p+(m-2*n+factorial(j))/(s*s)).sqrt())
 return [r('.005').exp()*((s*s).exp()/2).sqrt()*(A[j]+B[j+1]+2*j*B[j-1])/factorial(j-1) for j in range(2,7)]
def own_deriv(m):
 cost=own_fee()
 v=hi(m[1])
 return [(2 if j==2 else 0)-2*j*(m[j-1] if j<=5 else pm(hi(m[5])*s**(j-6)))/factorial(j-1)+pm(cost[j-2]*v*v) for j in range(2,7)]
@lru_cache(None)
def far():
 g=r('5.706')
 def B(n,y):return r(1.08)*(n*g+1)**3*(r(y)-(n-1)*g*g).exp()
 # 2.7 * E exp(11 |Z| /12) < 8.4
 assert (r(2)+R(9)/144)*(R(36)/144).exp()<r(2.7)
 assert r(2.7)*2*((R(11)/12)**2/2).exp()<r(8.4)
 return [r(8.4)*(6*B(2,5.765)*(2*g+1)**(j-1)+22*B(3,25.554)*(3*g+1)**(j-1))/factorial(j-1) for j in range(2,7)]
def gauss_abs(k):
 w=[R(1),(2/cp.PI).sqrt()]
 for j in range(2,k+1):w.append((j-1)*w[j-2])
 return w
def ray_deriv(d,l,W,r0,r1,inner):
 counts['pair_ray']+=1
 assert r('6.6')<d<r('8.2') and 0<l<8
 mp=hi(d)/2+hi(l)/hi(d)
 assert lo(d)**2>2*hi(l)
 V=r(.005)
 U=r(.364)
 G=lo(d)/2-hi(l)/lo(d)-U
 assert G>0
 A=(V).exp()*(1+V/U**2*((mp*U).exp()-1-mp*U))
 a=mp if inner else hi(d)/2
 W=hi(W)/lo(d)**2
 moments=gauss_abs(10)
 def weighted(p):
  # E p(y+|Z|)
  return P([sum(p[j]*comb(j,i)*moments[j-i] for j in range(i,p.degree()+1)) for i in range(p.degree()+1)])
 def cost(a0):
  x=P([a0+a+U,1]);y=P([a0+mp+2*U,1]);z=P([a0+hi(d)+3*U,1])
  K=poly_he(x,9,True)
  out=[]
  for j in range(2,7):
   H=weighted(K[j]*y+j*K[j-1])*z*(2 if inner else 1)
   M=max(hi(H[k]*factorial(k)/G**k) for k in range(H.degree()+1))
   out.append(M*(-G*a0).exp()*A*W/factorial(j-1))
  return out
 return [hi((r0*a).max(r1*b)) for a,b in zip(cost(R(0)),cost(r(4.6)))]

def ray_own(m,a,b):
 counts['own_ray']+=1
 V=hi(m[1]).min(r(.003008))
 R0=hi(a.max(b));E=R0*(V/2).exp()
 assert E<1
 t=(2*(2/E).log()).sqrt()
 C=s+r(.607)
 D=E*C
 norms=gauss_abs(12)
 phi=cp.phi(t);phi0=cp.phi(R(0))
 tt=[cp.Q(t),phi]
 for k in range(2,13):tt.append((k-1)*tt[k-2]+t**(k-1)*phi)
 def beta(power,t):
  assert 0<t<1
  def sup(n):return (n/(t*R(1).exp()))**(R(n)/2) if n else R(1)
  return (sup(power+1)+(s+r(.607)/(1-t).sqrt())*sup(power))*phi0*((1-t)*E.log()).exp()*cp.PI*t/(cp.PI*t).sin()
 def pos(k):
  a=E*phi0*(C*t**(k+1)/(k+1)+t**(k+2)/(k+2))+2*tt[k+1]+(s+1)*tt[k]
  center=(R(k+1)/2)/(-E.log())
  b=beta(k,center.min(r(.68)))
  return hi(a),hi(b)
 first,second=zip(*(pos(j) for j in range(10)))
 k=poly_he(P([0,1]),9)
 def cost(p,Q,n):
  neg=R(0);pos=R(0)
  for j,c in enumerate(p):
   a=c*Q[j]
   b=c*((-1)**j*norms[j]/2)*D**n
   pos+=a.max(R(0))+b.max(R(0))
   neg+=a.min(R(0))+b.min(R(0))
  return iv(neg,pos)
 out=[]
 for j in range(2,7):
  w=sqmoment(j,2*s);y=sqmoment(j,s)
  costb=((s*s).exp()*w+(w-2*y+factorial(j))/(s*s)).sqrt()
  K=hi((second[0]+D*D/2).sqrt())
  zz=cost(k[j],second,2)-2*j*cost(k[j-1],first,1)+pm(2*K*r(.005).exp()*V*costb)
  out.append(zz/factorial(j-1))
 return out

def deriv(C,i,arithmetic=arithmetic):
 counts['deriv']+=1
 assert C.n in (7,8) and len(C.S)==C.n+1
 H=own_deriv(C.S[i])
 n=C.n
 def add(X,o):
  return [a+b*o**j for j,(a,b) in enumerate(zip(H,X),2)]
 H=add([pm(x) for x in far()],1)
 for o in (-1,1):
  j=i+o
  if 0<=j<=n:
   b=min(i,j)
   d=C.d[b];l=o*C.l[b]
   arm=C.sides[int(b<4)]
   index=(3-b) if b<4 else (b-4)
   assert arm.corr[index][0]>0 and arm.f[index]>0
   pressure=arm.f[index]/arm.corr[index][0]
   inside=abs(i-4)<abs(j-4)
   A,F=arithmetic(d,l,C.S[i] if o==1 else flip(C.S[i]),C.S[j] if o==1 else flip(C.S[j]),pressure,inside)
   H=add(A,o)
   if i==0 or j==0 or i==n or j==n:
    t=0 if b==0 else 1
    f,g=C.L0[t]
    inner=(j in [n,0])
    assert inner==inside and 0<f<r('.00446') and 0<g<r('.02801')
    Z=ray_deriv(d,l if inner else -l,F,f,g,inner)
    H=add([pm(x) for x in Z],1)
  else:
   a,b=C.L0[int(o>0)]
   Q=ray_own(C.S[i],a,b)
   H=add(Q,o)
 H[0]=cap(H[0]+r(.08),iv(r(.08)/hi(C.L[i]),100))
 assert len(H)==5
 return [R(0)]+H+[pm(r('.998'))]
