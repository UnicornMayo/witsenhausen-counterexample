"""Two ordered comparisons. Shared supervisor, no meshes or observation quadratures."""
from flint import arb as A, arb_poly as P,ctx
from math import factorial,comb
import os
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=360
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
def half(d,c,n=22):
 # Multiply 1/(1+v) by the interpolation factor 1-((1-v)/2)^n.
 y=[A(0)]*(n+1)
 for j in range(n):
  k=sum(comb(i,j)*2**(n-1-i) for i in range(j,n))*A((-1)**j)/2**n
  y=[x+k*w for x,w in zip(y,raw(c+j*d,n))]
 assert all(x>0 for x in y)
 return [I(lo(x),hi(x)/(1-A(2)**(-n))) for x in y]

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
p=b-e;P=a('.5')+e
g=(a('.25')+1/r0**2)/h
out('derivatives h k b p P g',h,k,b,p,P,g)
assert h>a('1.50') and k>a('1.22') and b>a('.29') and p>a('.19') and P<a('.60')
assert a('.29')*a('.5')>M/r0**4 and g<a('.18')
assert a('.60')*a('1.66')<a('1.22') and a('.60')+a('1.66')*a('.18')<1
c,aa,t=a('.08'),a('.04'),a('.01752')
assert c*a('4.11')>a('.028')
assert a('1.02')*(1-a('.19'))<a('.99')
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
 assert a('.99')<al<a('1.02') and a('.99')<et<a('1.02')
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
  out('group '+str(n)+' sign '+str(i)+' '+test,a(d),x,u+a(d),l,f,G,c*(a(d)-z)-H*F)
  assert i*f>a('.00002')
  if test=='joint':
   assert -i*G>a('.00003') and c*(a(d)-z)-H*F>0
 for i in (-1,1):
  point(i,'8' if i<0 else '9.50',select(X,i),select(U,-i),'exist')
  if n==5:
   x0=select(U,i)+Z+(a('-.00435') if i<0 else a('.00500'))
   d=D+(a('-.00390') if i<0 else a('.00400'))
  else:
   x0=a('40.359' if i<0 else '40.386')
   d=a('8.7007' if i<0 else '8.7190')
  point(i,d,x0,select(U,i),'joint')
D,Z,L,Q,P=row('8.07401227 4.14635629 9.02546627 31.97209689073855 .01849597')
# Previous estimates include both signs of the displacement, independent of the mean.
X=Q+pm('.027')
U=Q-Z+pm('.00168')
r,err=row('.000015 2e-10')
B=L+q(Q).log()+pm('.00154')+I(0,r)
al=1+I(2440,4988)/10**6+pm(hi(a('4.32')*r))
eta=1+I(1886,3924)/10**6+pm(hi(a('1.453')*r))
rho=pm(hi(a('.45')*r+err))
delta=I(-a('9.15')*r,0)
e=I(0,'.000163')+pm(err)
nu=e-I(aa*a('.0177')*a('.719')**2,hi(aa*a('.03866')*a('.77')**2))-I('-.00155','.00131')
def L5(z):return P-t*(z-Z)
assert mag(X-Q)>a('.02285')+2*a('.00168')
decide(5,X,U,B,al,eta,rho,nu,L5,L5,delta)
z=Z+I('-.00435','.00500')
x=U+z;d=D+I('-.00390','.00400')
ll=B-I(q(hi(x)),q(lo(x))).log()
er=eta*I(binary(hi(d),lo(ll))[1],binary(lo(d),hi(ll))[1])+e
out('actual fifth T v d log price',x,U+d,d,ll,er)
assert a('31.966')<x<a('31.979') and mag(x-Q)<a('.00669')
assert a('35.894')<U+d<a('35.906') and a('8.070')<d<a('8.079')
assert mag(ll-L)<a('.01051') and a('.088')<er<a('.092')
# Joint linear support using the single incoming budget.
Lmax=a('1.34')
assert hazard(hi(x))<Lmax
U1=a('.00168');B1=a('.00154')
S=(B1**2+(U1*Lmax)**2+2*Lmax*B1*a('.00032')).sqrt()+a('4e-9')
logerror=S+a('.005')*Lmax+r
leak=2*a('8.2')*a('.00684')*phi(a('31.96')/5)/5
out('joint radius, final log error, phase transfer',S,logerror,leak/a('.85191'))
assert S<a('.00298') and logerror<a('.00970')
assert leak<a('2e-11')*a('.85191')
assert mag(x-Q)+a('.000149')<a('.00684')
assert lo(ll)-a('.000035')>a('9.0149') and hi(ll)<a('9.0360')
assert a('.0177')*(d-z-a('.0313'))-a('.0313')>a('.037')
assert a('.03866')*(d-z)/(1-a('.03866'))<a('.160')
assert U+d+a('.037')+a('3.75')>a('39.68')
assert d-z+a('.160')+a('4.4')<a('8.50')
assert a('.03866')*a('8.50')<a('.329')
assert q(a('40.09'))<a('9e-6')*a('6.5e-11')
assert U+d+a('.00002275')<a('35.906023') and q(hi(x))-q(a('40.09'))>a('6.5e-11')
X=I('40.09','40.76');U=I('35.894','35.906023')
B=I((q(a('31.979'))-q(a('40.09'))).log(),q(a('31.966')).log()+a('.0000014'))
def U6(z):return a('.01945')-a('.0192')*(z-a('4.47191'))
def L6(z):
 h=z-a('4.47191')
 return a('.0171')-a('.0192')*h-(a('.010')+c*abs(h))**2/a('.84')
assert mag(X-U-a('4.47191'))<a('.40')
assert a('.0192')+a('.16')*(a('.010')+c*a('.40'))/a('.84')<a('.028')
decide(6,X,U,B,I('.99849','1.00949'),I('.9977','1.0081'),pm('.000001'),I('-.00061','.000009'),U6,L6,I('-.0000147',0))
# check crossing into both possible stationary estimates
l,h,r,t=row('40.359 40.386 44.5947 44.625023')
P=r-a('.0241')+a('.0176')*(r-a('.0241')-h)+a('4.15')
om=q(P)/(q(h)-q(P))
out('endpoint, relative mass, support',P,om,r-a('.0241'),t+a('.03854')*(a('48.78')-l))
assert q(a('40.76'))-q(a('48.13'))>a('1e-17')
assert P>a('48.79424') and om<a('2.56e-7')
assert r-a('.0241')>a('44.55') and t+a('.03854')*(a('48.78')-l)<a('44.97')
assert mag(I(l,h)-a('40.3716631109235664'))<a('.0155')
print('PASS ordered absolute inversions')
