"""Keep the measured initial slope. Move the relative upper corner without changing its cut."""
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

  assert i*f>a('.00001')
  if test=='joint':
   assert -i*G>a('.0000015') and c*(a(d)-z)-H*F>0
   assert i*f>(a('.000140') if i<0 else a('.000010'))
   assert -i*G>(a('.000100') if i<0 else a('.0000015'))
 for i in (-1,1):
  point(i,'8' if i<0 else '9.50',select(X,i),select(U,-i),'exist')
  if n==5:
   x0=select(U,i)+Z+(a('-.00422') if i<0 else a('.004650'))
   d=D+(a('-.00370') if i<0 else a('.00368'))
  else:
   x0=a('40.359' if i<0 else '40.386')
   d=a('8.7007' if i<0 else '8.7190')
  point(i,d,x0,select(U,i),'joint')
r,h,V=row('.000015 .354 .001')
t=a('.04')
s=((h*h+4/(t*(1-t))).sqrt()-h)/2
B=(r*(V/2).exp())**(1-t)*A.pi()*t/(A.pi()*t).sin()*(s+h)*phi(A(0))*(-t*(1-t)*s*s/2).exp()
e=(V*((V+h*h)/2).exp()+B.sqrt())**2
out("separate upper",e)
# initially true measured v may be above .092 in error. Use prior Q ext via earlier .0227 and .0195.
Q,Z,D,L=row('31.97209689073855 4.14635629 8.07401227 9.02546627')
l=Q-a('.02285');u=Q+a('.02285')
Rmin=Q-Z-a('.00234')+D-a('.01952')+a('.036')+a('3.75')
N=q(u)-q(Rmin)
r=q(Rmin)/N
out('r rough',r,hazard(u))
ll=L+I('-.00229','.00184')+q(Q).log()-I(q(u),q(l)).log()+I(0,'.000015')
z=Z+pm('.02285')+pm('.00234')
out('measured',z,ll,m(l),m(u))
p=binary(a('8.054'),a('9.061'))[1]*a('1.005')+e+a('1e-9')
out('p initial',p)
d0=a('.03866');C=a('4.40')
# Use the tested central lower and the whole-law feasible upper, before rounding down to .5398.
rad=a('.9')
price=a('.16692231009554017380')-a('3.303e-16')
allowance=a('.166922310095540647682618268095951')-price
assert allowance<rad**2*a('1e-15')
assert rad*a('.00246')+a('5e-10')<a('.002215')
assert rad*a('.00228')+a('3e-9')<a('.00229')
out('intercept and allowance',price,allowance)
delta=a('.000125')
Dplus=a('8.07769227')
assert a('.08')*delta<a('.000010000001')
change=a('.04')*(a('.0216')-a('.0177'))*a('.747')**2-(a('.08')*Dplus-a('.01752'))*delta
assert change<a('8.5e-6')
out('upper price change',change)
# Horizontal and parameter signs for the two corners, including both signs of Y.
assert hazard(a('31.94'))*m(a('32.01'))>a('.90')
assert a('1.25')*a('.22')*a('.18')>a('.008')
assert a('.08')*(a('8.070')-a('4.16')-a('.8'))-a('.00002')>a('.18')
assert a('.08')*(a('8.070')-a('4.15'))-a('.78')*a('1.005')*a('.095')*a('8.08')/2>a('.012')
assert s>0 and e<a('.000045')
assert a('.0227')+a('.000149')<a('.02285')
assert a('.0195')+a('.09158')*a('.00012')<a('.01952')
assert a('8.054')<D+pm('.01952')<a('8.094')
assert a('.0177')*(a('8.054')-a('4.172')-a('.0313'))-a('.0313')>a('.036')
assert a('6.5e-11')<N and r<a('.000015')
assert a('4.121')<Z+pm('.02285')+pm('.00234')<a('4.172')
assert a('8.990')<ll<a('9.061') and m(l)<a('.749') and m(u)-a('9.15')*a('.000015')>a('.747')
assert a('.03866')*a('9.15')<a('.354')
assert 1+a('.004160')+a('2.1')*r<a('1.005')
assert p<a('.095')
t=a('.01752')
D,Z,L,Q,P=row('8.07401227 4.14635629 9.02546627 31.97209689073855 .01849597')
# Previous estimates include both signs of the displacement, independent of the mean.
X=Q+pm('.028')
U=Q-Z+I('-.00183','.002215')
r,err=row('.000015 2e-10')
B=L+q(Q).log()+I('-.00229','.00184')+I(0,r)
al=1+I(2370,5060)/10**6+pm(hi(a('8')*r))
eta=1+I(1640,4160)/10**6+pm(hi(a('2.1')*r))
rho=pm(hi(a('.45')*r+err))
delta=I(-a('9.15')*r,0)
e=I(0,'.000045')+pm(err)
nu=e-I(aa*a('.0177')*a('.747')**2,hi(aa*a('.03866')*a('.749')**2))-I('-.00154','.00129')
def L5(z):return P-t*(z-Z)
assert mag(X-Q)>a('.02285')+2*a('.00234')
decide(5,X,U,B,al,eta,rho,nu,L5,L5,delta)
z=Z+I('-.00422','.004650')
x=U+z;assert lo(x)<a('31.96604689073855') and hi(x)>a('31.97896189073855');d=D+I('-.00370','.00368')
ll=B-I(q(hi(x)),q(lo(x))).log()
er=eta*I(binary(hi(d),lo(ll))[1],binary(lo(d),hi(ll))[1])+e
out('actual fifth T v d log price',x,U+d,d,ll,er)

assert a('31.966')<x<a('31.979') and mag(x-Q)<a('.00687')
assert a('35.894')<U+d<a('35.906') and a('8.070')<d<a('8.079')
assert a('.088')<er<a('.092')
assert hazard(u)<a('1.31') and mag(x-Q)+a('.000149')<a('.00702')
# Coefficient vectors with disjoint rank and action columns and opposite common phase.
support=rad*((a('.00246')*a('1.31'))**2+a('.00228')**2).sqrt()+a('4e-9')
final=support+a('.004650')*a('1.31')+a('.000015')
leak=2*a('8.2')*a('.00702')*phi(a('31.96')/5)/5
out("combined mean/log support, log error, phase transfer",support,final,leak/a('.85191'))
assert support<a('.003948') and final<a('.009661') and leak/a('.85191')<a('2e-11')
assert a('9.02546627')-final-a('.000035')>a('9.0149') and a('9.02546627')+final<a('9.0360')
assert a('.0177')*(d-z-a('.0313'))-a('.0313')>a('.037')
assert a('.03866')*(d-z)/(1-a('.03866'))<a('.160')
assert U+d+a('.037')+a('3.75')>a('39.68')
assert d-z+a('.160')+a('4.4')<a('8.50')
assert a('.03866')*a('8.50')<a('.329')
t0=a('31.95')
v0=A(25)/(t0+50/(t0+75/(t0+100/t0)))
assert v0>a('.748') and 25-t0*v0-v0**2<a('.542')
assert a('.542')*a('.03866')**2<a('.000811')
assert d-a('.24')>a('7.80') and d+a('7.51')-a('.23')>a('15.1')
print("PASS with translated relative corner, initial slope only, no exterior credit")
