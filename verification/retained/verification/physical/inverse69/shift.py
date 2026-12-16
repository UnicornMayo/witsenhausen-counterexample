"""One-point risk and derivative using binary moments with no observation quadrature."""
from flint import arb as A, arb_poly as P,ctx
from math import factorial,comb
import os
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=420
def a(x):return A(str(x)) if not isinstance(x,A) else x
def pm(x):return A(0,a(x))
def I(x,y):return a(x).union(a(y))
def lo(x):return a(x).lower()
def hi(x):return a(x).upper()
def mag(x):return hi(abs(a(x)))
def out(name,*v):print(name,*[t.str(10) for x in v for t in (lo(x),hi(x))],flush=True)
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def tail(x):return (x/A(2).sqrt()).erfc()/2
def raw(c,n):
 m=[tail(c)/phi(c)]
 m.append(1-c*m[0])
 for i in range(2,n+1):m.append((i-1)*m[-2]-c*m[-1])
 assert all(x>0 for x in m)
 return m
def half(d,c,n=16):
 # Multiply 1/(1+v) by the interpolation factor 1-((1-v)/2)^n.
 y=[A(0)]*(n+1)
 for j in range(n):
  k=sum(comb(i,j)*2**(n-1-i) for i in range(j,n))*A((-1)**j)/2**n
  y=[x+k*w for x,w in zip(y,raw(c+j*d,n))]
 assert all(x>0 for x in y)
 return [I(lo(x),hi(x)/(1-A(2)**(-n))) for x in y]
def folded(d,L,s):
 v=L/d-s
 assert v>0
 def signs(k):
  return half(d,d/2-v-k),half(d,d/2+v-k)
 u,w=signs(0)
 z=u[0]+w[0]
 def signed(j):return ((-1)**j*u[j]+w[j])/z
 def tilted(k):
  m,n=signs(k)
  return [(x+y)/z for x,y in zip(m,n)]
 return z,signed,tilted
def data(d,L,s):
 m,n=lo(d),hi(d);b,c=lo(L),hi(L)
 z0,l,_=folded(n,b,s)
 z1,u,tilted=folded(m,c,s)
 g=I(n/2-b/n,m/2-c/m)
 x=I(m/2+b/m,n/2+c/n)
 assert m*m>2*c
 Z=I(phi(hi(g)+s)*z0,phi(lo(g)+s)*z1)
 m1=I(l(1),u(1));m2=I(l(2),u(2))
 J=x+s
 out('d L x g Z m1 m2',d,L,x,g,Z,m1,m2)
 p=Z*d*(J+m1)
 dp=Z*d*(1-(g+s)*J+(J-g-s)*m1+m2)
 out('point shift, price, force',p,dp,s*s+p,2*s+dp)
 return p,dp,Z,m1,m2,x,g,tilted,[I(l(i),u(i)) for i in range(11)]

def evaluate(d,L,s,V1,h1,v,V2,h2,k,M0,back,e1,front):
 assert h1<=h2 and 0<=s<a('.31')
 assert hi(d)+h1>h2 and back>hi(d)+h1
 p,dp,Z,m1,m2,x,g,tilted,M=data(d,L,s)
 def he(x,n,absolute=False):
  y=[P([1]),x]
  for j in range(2,n+1):
   y.append((x*y[-1]+(1 if absolute else -1)*y[-2])*(A(1)/j))
  return y[n]
 def dot(p,m):
  assert p.degree()<len(m)
  return sum(t*m[j] for j,t in enumerate(p.coeffs()))
 def co(J,U,V,a,b):
  r=J*(b-a)
  return U+V-(r*(w+s)+r.derivative())*(A(1)/d)
 X=P([x,1]);w=P([g,-1])
 L0=[A(0),A(0)]
 for i in [2,3,4]:
  for site in [0,1]:
   z=X if site==0 else w
   m,b,c=[he(z,j) for j in [i,i-1,i-2]]
   Z0=P([0]);J=d*(X+s)
   if site==0:
    U=-(d+X+s)*b+c;V=Z0;aa=m;ff=Z0;bb=b;kk=Z0
   else:
    U=Z0;V=(w-s)*b-c;aa=Z0;ff=m;bb=Z0;kk=b
   V0=co(J,U,V,aa,ff)
   V1d=co(d-(w+s)*J,-(w+s)*U-bb,-(w+s)*V-kk,aa,ff)
   vj=v[i] if site==0 else k[i]
   y,z=[Z*dot(K,M)*vj for K in [V0,V1d]]
   out('signed '+str((i,site)),y,z)
   L0[0]+=y;L0[1]+=z
 out('linear',*L0)
 # Costs via nonnegative polynomials in |t|.
 r=P([0,1]);A0=hi(x)+r;B0=hi(g)+r
 d0=hi(d)
 J=d0*(A0+s);J1=(B0+s)*J+d0
 def err(A,B,C,F,K,Q):
  U=(d0+A0+s)*B+C
  V=(B0+s)*K+Q
  return U+V+J*(A+F),(B0+s)*(U+V)+B+K+J1*(A+F)
 def rem(h,y,m):return [(h*hi(m)*(h*y[0]).exp())*he(y+h,j,True) for j in (5,4,3)]
 def positive(p,e):
  assert all(lo(t)>=0 for t in p.coeffs())
  return hi(Z*dot(p,e))
 R1=rem(h1,A0,v[4]);R2=rem(h2,B0,k[4])
 err1=err(*R1,*R2)
 ea=tilted(h2)
 linear=[positive(v,ea) for v in err1]
 out('tail',*linear)
 def simple(h,y,m):
  return [sum([mag(m[j])*he(y,j-k,True) for j in (2,3)])+hi(m[4])*(h*y[0]).exp()*he(y+h,4-k,True) for k in (0,1,2)]
 A1=simple(h1,A0,v);A2=simple(h2,B0,k)
 AA,B,C=A1;F,K,Q=A2
 U0,V0=err(*A1,*A2)
 C0=(V1.max(V2)/2).exp()
 T=(B0+s)*K+Q
 Y=(AA+F)*C0
 nonlin=[Y*(U0+T*C0),Y*(V0+(T*(B0+s)+K)*C0)]
 eb=tilted(h2*2)
 non=[positive(t,eb) for t in nonlin]
 out('quadratic',*non)
 # Within group
 rms=V2*((V2+h2**2)/2).exp()
 mean=rms*(((s*s).exp()-1).sqrt()+V2*(h2**2/2).exp()/A(2).sqrt())
 sq=V2**2*(s*s+(h2*h2).exp())*(V2+2*h2*s).exp()


 # Signed bounds for the separate population at shift s.
 r0=rms*V2*(h2**2/2).exp()/A(2).sqrt()
 df=sq.sqrt()*V2*((V2+h2*h2+2*h2*s)/2).exp()*2
 selfp=I(-2*s*mean,2*s*r0+sq)
 selfd=I(-2*mean-2*s*rms*((1+s*s)*(s*s).exp()).sqrt()-df,2*r0+df)
 out('own signed',selfp,selfd)
 # Restore arbitrary earlier and later actions by the two nearest-separation tests.
 e0=1/M0
 def noise_bound(x):
  f=[tail(x),phi(x)]
  for i in (2,3): f.append((i-1)*f[-2]+x**(i-1)*f[1])
  y=P([0,1]);r=2*y+s+(-2*M0.log()+V2).sqrt()
  return [2*dot(r*r,f),2*dot(r*(2+y*r),f)]
 assert hi(d)+h1+s<10
 def addback(low,up):
  # Signs reversed for the earlier component. Break on y in [-low,up].
  def one(mass,D,t,b):
   K=low.max(up);p=s+K
   A0=hi(d)+h1
   y=t+D-b
   assert y>0 and y-t>2/D
   weight=mass*tail(y)*(V2/2+t*D).exp()
   w=(A0+s)*(A0+K)+(D+s)*(D+K)
   return weight*w,weight*(p*w+A0+D+2*s)
  e,a0=one(e0,back,-s,low)
  if front>0:
   v,b0=one(e1,front,s,up)
  else:
   # In the absence of an entering gap, bound every distance in [0,up+1] first.
   D=up+1;v,b0=one(e1,D,s,up)
   K=low.max(up);bK=hi(d)+h1
   w=(bK+s)*(bK+K)+(D+s)*(D+K)
   env=e1*(V2/2+s*D).exp()
   v=v.max(env*w)
   b0=b0.max(env*((s+K)*w+bK+D+2*s))
  tailp,taild=[x+y for x,y in zip(noise_bound(low+s),noise_bound(up-s))]
  out('remote',e,a0,v,b0,tailp,taild)
  return e+v+tailp,a0+b0+taild
 om=addback(a('5.6'),a('5.5'))
 res=[pm(hi(x+y+z)) for x,y,z in zip(linear,non,om)]
 x=p+L0[0]+res[0]+selfp+s**2
 y=dp+L0[1]+res[1]+selfd+2*s
 out('unadjusted',x,y)
 if front>0:
  z0=a('4.47191')
  u=x+a('.04')*s**2-a('.08')*z0*s
  z=y+a('.08')*s-a('.08')*z0
  out('profile',u,z)
  assert a('.0171')<u<a('.01945') and mag(z)<a('.010') and x<a('.104')
  assert mag(y)<a('.35')
 return x,y

m4=(a('.000850'),a('.24'),[None,None,I(808,850)/10**6,I(40,48)/10**6,I(0,8)/10**6])
m5=(a('.000981'),a('.34'),[None,None,I(0,981)/10**6,I(-94,94)/10**6,I(0,9)/10**6])
m6=(a('.000581'),a('.367'),[None,None,I(0,581)/10**6,I(-45,45)/10**6,I(0,4)/10**6])
evaluate(I('8.070','8.079023'),I('9.0149','9.0360'),a('.24'),*m4,*m5,a('6.5e-11'),a('15.1'),a('.000009'),a('8.09'))
for shift in ('0','.13','.25','.30'):
 p,y=evaluate(I('8.708','8.710'),I('12.3775','12.3786'),a(shift),*m5,*m6,a('1e-17'),a(16),a('.00000029'),A(0))

 if shift=='0':assert p<a('.102') and y<0
 if shift=='.13':assert p<a('.087') and y>a('.049')
 if shift=='.25':assert a('.1089')<p<a('.1109') and a('.347')<y<a('.357')
 if shift=='.30':assert y>a('.466')
assert (1-2*a('.104').sqrt())*(-a('.24')**2/2).exp()-(a('.104')+a('.35')*a('.24'))/2>a('.24')
print('PASS full shifted prices without integration panels')
