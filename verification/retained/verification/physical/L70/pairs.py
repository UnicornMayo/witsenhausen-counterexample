"""Independent force and mass-derivative bounds. Two nested rectangles, ordinary interval operations."""
from flint import arb as A, arb_poly as P,ctx
from math import factorial,comb
import os
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=600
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
def half(d,c,n=20):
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

 return p,dp,Z,m1,m2,x,g,tilted,[I(l(i),u(i)) for i in range(15)]


def row(s):return tuple(a(x) for x in s.split())
def he(x,n,absolute=False):
 y=[P([1]),x]
 for j in range(2,n+1):y.append((x*y[-1]+(1 if absolute else -1)*y[-2])*(A(1)/j))
 return y[n]
def dot(p,m):
 assert p.degree()<len(m)
 return sum(t*m[j] for j,t in enumerate(p.coeffs()))
def bound(dl,du,l,r,which):
 n=7
 d=I(dl,du);L=I(l,r)
 _,_,_,m1,m2,x,w,tilt,M=data(d,L,A(0))
 loF=lo(d)*(lo(d)**2/4-1-(hi(L)**2+11)/lo(d)**2)
 loE=lo(d)*(lo(x)+lo(m1))
 out('baselines',loF,loE)
 assert loF>0 and loE>0 and lo(x)>2 and lo(w)>2
 def moments(L,V,o,p,q,h):
  v=[None,None,I(L,V),I(o,p),I(0,q)]
  for j in range(5,n+1):
   v.append(I(-1 if j%2 else 0,1)*a(q)*h**(j-4))
  return v
 if which==6:
  H,K,side=row('.34 .367 .0241')
  M1=moments(0,'.000981','-.000008','.000094','.000009',H)
  M2=moments(0,'.000581','-.000045','.000004','.0000031',K)
 else:
  assert which==5
  H,K,side=row('.24 .354 .0313')
  M1=moments('.000808','.000850','.000040','.000048','.000008',H)
  M2=moments(0,'.000981','-.000094','.000008','.000009',K)
 W=P([w,-1]);X=P([x,1]);Y=P([0,1])
 base=[dot((X*W-1)*d,M),dot(X*d,M)]
 assert base[0]>0 and base[1]>0
 correction=[A(0),A(0)]
 for z,b,m,sgn in [(X,W,M1,1),(W,X,M2,-1)]:
  for j in range(2,n):
   Ht=he(z,j);Hw=he(z,j+1)
   r=(j+1)*(b*b-1)*Hw-j*b*Ht-he(z,j-1)
   q=sgn*((j+1)*b*Hw-(j-1)*Ht)
   for i,K0 in enumerate((r,q)):
    den=base[i].intersection(I(loF if not i else loE,hi(base[i])))
    ratio=dot(K0,M)/den
    correction[i]+=I(lo(m[j])*ratio,hi(m[j])*ratio)
 out('signed terms',*[v*10**6 for v in correction])
 t1=tilt(K);t2=tilt(2*K)
 def major(z,m,h,limit):
  y=P([hi(z),1])
  res=[mag(m[n])*(limit*hi(z)).exp()*he(y+h,n-j,True) for j in range(3)]
  tot=[xx+sum(mag(m[i])*he(y,i-j,True) for i in range(2,n)) for j,xx in enumerate(res)]
  return res,tot
 # Note V is reflected, hence the positive envelope is side.
 (A0,B0,C0),(AA,BB,CC)=major(x,M1,H,H)
 (F0,K0,Q0),(FF,KK,QQ)=major(w,M2,K,side)
 X=hi(x)+Y;W=hi(w)+Y;D=hi(d)
 def nonnegative(p,m):
  assert all(v>=0 for v in p.coeffs())
  return hi(dot(p,m))
 left=X*(W*W-1)*A0+D*W*B0+W*C0+W*(X*X-1)*F0+D*X*K0+X*Q0
 right=(X*W+1)*(A0+F0)+D*(B0+K0)+C0+Q0
 def upper(p,q):
  return P([hi(p[i]).max(hi(q[i])) for i in range(max(p.degree(),q.degree())+1)])
 mag0=upper(AA,FF)
 r0=mag0+a('.0005')
 inv=a('1.001')
 E1=upper((W*(D+X)-1)*BB+W*CC,(X*(D+W)-1)*KK+X*QQ)
 nf=inv*(D*(X*W-1)*r0*r0*a('.25')+r0*E1+2*D*BB*KK+CC*KK+BB*QQ)
 S=W*KK+QQ
 ne=inv*(S*r0*inv+mag0*(S+(D+X)*BB+CC+D*X*r0))
 for i,(z,p,b) in enumerate(((left,nf,loF),(right,ne,loE))):
  M=hi(nonnegative(z,t1)/b);N=hi(nonnegative(p,t2)/b)
  out('linear, nonlinear',M,N)
  correction[i]+=pm(M+N)
 out('price corrections',*correction)
 return correction

def q(x):return tail(x/5)
def hazard(x):return phi(x/5)/(5*q(x))
def m(x):return 25*hazard(x)-x
def binary(d,L):
 c=d/2-L/d
 u=half(d,c)
 w=half(d,d-c)
 z=u[0]+w[0]
 t=(w[1]-u[1])/z
 tt=(w[2]+u[2])/z
 g=L/d
 return d*phi(c)*z*(d**2/4-1-g*g-2*g*t-tt),d*phi(c)*z*(d/2+g+t)
def row(s):return tuple(a(x) for x in s.split())
# Uniform signed derivatives. The absolute fourth moment follows from an exponential envelope.
r0,l0=row('8 13.20')
M=l0*l0+11
N=l0**4+66*l0*l0+490
assert 32/A.pi()<11 and 1536/A.pi()<490
h=r0/4-1/r0-M/r0**3
k=h-(a('.25')+1/r0**2+3*M/r0**4)/h
b=a('.5')-l0/r0**2
e=(2*l0/r0**3+(N*M).sqrt()/r0**5)/h
p=b-e;pmax=a('.5')+e
g=(a('.25')+1/r0**2)/h
out('derivatives h k b p P g',h,k,b,p,pmax,g)
assert h>a('1.50') and k>a('1.22') and b>a('.29') and p>a('.19') and pmax<a('.60')
assert a('.29')*a('.5')>M/r0**4 and g<a('.18')
assert a('.60')*a('1.66')<a('1.22') and a('.60')+a('1.66')*a('.18')<1
c,aa,t=a('.08'),a('.04'),a('.01752')
assert c*a('4.11')>a('.028')
assert a('1.03')*(1-a('.19'))<a('.99')
assert c*(a('8')-a('4.90')-a('.80'))-a('.00002')>a('.18')
assert a('1.25')*a('.19')*a('.18')>c*a('.1')
assert c*a('.59')>a('.00002')
assert c*(a('8')-a('4.90'))>a('.028')
assert hazard(a('40.76'))<a('1.66') and hazard(a('31.94'))>a('1.25')
assert m(a('31.94'))<a('.8') and m(a('40.76'))-a('.00015')>a('.59')
assert hazard(a('31.94'))*m(a('32.01'))>a('.90')
def checks(X,U,B,al,et,rho,nu):
 assert a('31.94')<X<a('40.76001')
 assert a('1.25')<hazard(lo(X)) and hazard(hi(X))<a('1.66')
 assert a('4.11')<X-U<a('4.90')
 assert a('8.90')<B-I(q(hi(X)),q(lo(X))).log()<a('13.20')
 assert a('.99')<al<a('1.03') and a('.99')<et<a('1.03')
 assert mag(rho)<a('.00002')
def select(x,i):return lo(x) if i<0 else hi(x)
def decide(n,X,U,B,al,et,rho,nu,upper,lower,delta):
 checks(X,U,B,al,et,rho,nu)
 def point(i,d,x,u,test):
  l=select(B,i)-q(x).log()
  z=x-u
  F,E=binary(a(d),l)
  A,H,R,N,M=[select(y,i) for y in (al,et,rho,nu,delta)]
  f=c*(a(d)-z-m(x)-M)-A*F-R
  G=aa*a(d)*(a(d)-2*z)+H*E+N-(upper(z) if i<0 else lower(z))
  out(str((n,i,d,test)),l,f,G,c*(a(d)-z)-H*F*a('.81'))
  assert i*f>a('.006')
  if test=='joint':
   assert -i*G>a('.009') and c*(a(d)-z)-H*F*a('.81')>0
   assert a('12.30')<l<a('12.45')
 for i in (-1,1):
  point(i,'8' if i<0 else '9.50',select(X,i),select(U,-i),'exist')
  x0=a('40.335' if i<0 else '40.410')
  d='8.665' if i<0 else '8.75'
  point(i,d,x0,select(U,i),'joint')
  point(i,d,x0,select(U,-i),'spacing')
X=I('40.09','40.76');U=I('35.894','35.906023')
B=I((q(a('31.979'))-q(a('40.09'))).log(),q(a('31.966')).log()+a('.0000014'))
def U6(z):return a('.01945')-a('.0192')*(z-a('4.47191'))
def L6(z):
 h=z-a('4.47191')
 return a('.0171')-a('.0192')*h-(a('.010')+c*abs(h))**2/a('.84')
assert mag(X-U-a('4.47191'))<a('.40')
assert a('.0192')+a('.16')*(a('.010')+c*a('.40'))/a('.84')<a('.028')


# Per unit outward ratio choose round constants 20, 4 from the elementary bound.
D,L,h,V,r=row('8.07 13.2 .367 .001 .0000014')
x0,y0=row('7.8 8.07')
v=h/D
K=a('.5')-L/D**2
assert K*D*D-h*D>16 and v<a('.05')
assert a('.25')-1/D**2-(L*L+11)/D**4>a('.19')
assert ((1-K+v)**2+1/D**2).sqrt()+v<a('.9')
u=h*(a('9.5')/2+L/a('9.5'))
assert (V/2).exp()*(1+V*((u.exp()-1-u)/(h*h)))<a('1.048')
p=P([0,1])
assert (V/2).exp()<a('1.001')
polys=(a('1.048')/a('.19')*(a('2.15')+p)*((a('.9')+p)**2+a('.02')),a('2.096')*a('1.001')*(a('1.15')+p)*(a('.9')+p))
for p,v in zip(polys,(20,4)):
 assert all(c>=0 and c*factorial(j)<v*16**j for j,c in enumerate(p.coeffs()))
err=30*(x0+y0+12)**3*(-x0*y0).exp()/a('6.5e-11')
assert err<a('1e-9')
assert r*(a('.08')*(a('4.40')+25/a('48.13'))+a('.155')/a('4.15'))+err<a('.000001')
assert a('.04')*a('.03854')*a('.61')**2+err<a('.00061')
t=a('.04')
s=((h*h+4/(t*(1-t))).sqrt()-h)/2
v=(r*(V/2).exp())**(1-t)*A.pi()*t/(A.pi()*t).sin()*(s+h)*phi(A(0))*(-t*(1-t)*s*s/2).exp()
own=(V*((V+h*h)/2).exp()+v.sqrt())**2
assert own+err<a('.000009')
assert hi(X)-lo(U)<a('4.87') and lo(X)-hi(U)>a('4.18')
assert a('11.70')<B-I(q(hi(X)),q(lo(X))).log()<a('13.20')
assert a('8.10')-a('.00002275')>a('8.07')
assert a('9.44')+a('.0241')<a('9.50')
assert a('.0313')**3/4<a('8e-6') and a('.0241')**3/4<a('4e-6')
assert q(a('31.979'))-q(a('40.09'))>a('6.5e-11')
assert q(a('40.76'))-q(a('48.13'))>a('1e-17')
assert (a('10.5')*a('.0000014')-a('.0000147')).contains(A(0))
def price_box(d,left,right):
 width=pm((a('20') if left=='.992' or left=='.99849' else a('4'))*r)
 assert a(left)<1+d+width<a(right)
f,e=bound(*row('8.054 8.094 8.990 9.061'),5)
assert 2370<f*10**6<5060 and 1640<e*10**6<4160
print("PASS. Fifth compact pair.")
f,e=bound(*row('8.07 9.50 11.70 13.20'),6)
price_box(f,'.992','1.025');price_box(e,'.994','1.015')
decide(6,X,U,B,I('.992','1.025'),I('.994','1.015'),pm('.000001'),I('-.00061','.000009'),U6,L6,I('-.0000147',0))

# Apply the same calculation again before the final sharp inversion of L69.
f,e=bound(*row('8.665 8.750 12.30 12.45'),6)
price_box(f,'.99849','1.00949')
price_box(e,'.9977','1.0081')
print('PASS independent nested comparison, compact and omitted allowances.')
