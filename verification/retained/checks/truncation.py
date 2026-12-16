"""Tail test of the five-standard-deviation proxy on a fixed full Gaussian design."""
from pathlib import Path
from flint import arb as R,ctx
from math import factorial
import hashlib,json
if not __debug__: raise SystemExit('Enable assertions to check truncation bounds')
ctx.prec=256
data=(Path(__file__).parent/'proof'/'I67'/'data'/'base.json').read_bytes()
assert hashlib.sha256(data).hexdigest()=='0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41'
raw=json.loads(data)
cuts=list(map(R,raw['cuts']))
panels=[(cuts[j],cuts[j+1],list(map(R,x['coefficients']))) for j,x in enumerate(raw['pieces'])]
for side in [-1,1]:
 # As in whole.py, use each exterior shift and slope 2e-11 from its cut.
 i=0 if side<0 else 1
 edge=R(raw['exterior'][i]['shift'])
 l,h=sorted([R(side*120),cuts[-i]])
 d=(h-l)*R('1e-11')
 panels.append((l,h,[edge+side*d,d]))
panels=sorted(panels,key=lambda z:z[0])
assert len(panels)==21
previous=R(-1000)
nodes=192; degree=94; rate=32; end=45
rule=[R.legendre_p_root(nodes,i,weight=True) for i in range(nodes)]
assert all(abs(u)<1 and w>0 for u,w in rule)
n=(2*R.pi()).rsqrt()
def phi(y):return n*(-y*y/2).exp()
def Q(t):return (t/R(2).sqrt()).erfc()/2
def leg(c,x):
 # Clenshaw evaluation in Legendre basis
 a=b=R(0)
 for j in range(len(c)-1,-1,-1):
  a,b=c[j]+(2*j+1)*x*a/(j+1)-(j+1)*b/(j+2),a
 return a
G=[[R(0)]*(2*rate*end+1) for _ in range(3)]
cost=R(0)
for l,h,c in panels:
 assert h-l>0 and h-l<40
 assert c[1]>sum(abs(v)*i*(i+1)/2 for i,v in enumerate(c) if i>1)
 assert previous<leg(c,R(-1))
 previous=leg(c,R(1))
 assert abs(c[0])<88 and sum(abs(z)*2**j for j,z in enumerate(c) if j>0)<1
 assert sum(map(abs,c[1:]))<R('.2')
 assert sum(map(abs,c))<6+(0 if l<0<h else min(abs(l),abs(h)))
 mm=[R(0)]*(degree+3)
 for u,w in rule:
  x=(h+l+(h-l)*u)/2
  s=leg(c,u)
  p=w*(h-l)*phi(x/5)/10
  cost+=p*(s-x)**2/25
  v=s-c[0]; wt=p*phi(v)
  for j in range(degree+3):mm[j]+=wt;wt*=v
 mat=[[mm[j+k]/factorial(j) for j in range(degree+1)] for k in range(3)]
 addr=int(float(c[0])*rate)
 assert abs(c[0]*rate-addr)<2
 for k in range(max(0,addr-28*rate-2),min(end*rate,addr+28*rate+2)+1):
  t=R(k)/rate-c[0]
  if abs(t)>28:continue
  assert abs(t)<=28
  # Evaluate moments centered on observation. No division until the full panel sum.
  w=(-t*t/2).exp()
  a,b,d=[v[-1] for v in mat]
  for j in range(degree-1,-1,-1):
   a,b,d=mat[0][j]+t*a,mat[1][j]+t*b,mat[2][j]+t*d
  ix=k+rate*end
  G[0][ix]+=w*a;G[1][ix]+=w*(b-t*a);G[2][ix]+=w*(d-2*t*b+t*t*a)
# Exact oddness, including both affine extensions.
from fractions import Fraction as Fr
for x,y in zip(raw['cuts'],raw['cuts'][::-1]):assert Fr(x)==-Fr(y)
for A,B in zip(raw['pieces'],raw['pieces'][::-1]):
 assert len(A['coefficients'])==len(B['coefficients'])
 for j,(x,y) in enumerate(zip(A['coefficients'],B['coefficients'])):
  assert Fr(x)==(-1)**(j+1)*Fr(y)
assert Fr(raw['exterior'][0]['shift'])==-Fr(raw['exterior'][1]['shift'])
# See proof/Gaussian-tails.md. Both centered moments used below have
# the same absolute allowance, including panels skipped by the kernel sum.
assert end+88+1<=134 and 134*R(5).exp()/(10*R.pi())<1000
assert 240*phi(R(0))/5<20
quaderr=4*240*1000*R(2)**(1-2*nodes)
tay=R('5.6').exp()*R('5.6')**(degree+1)/factorial(degree+1)
assert tay<R('1e-63')
meshbudget=quaderr+20*(29*tay+28*phi(R('27.8')))+2*Q(R(24))
assert meshbudget<R('1e-45')
print('absolute mesh moment error bound',meshbudget)
g={}
err=R(0,'1e-45')
print('min likelihood with allowance',min(G[0][rate*end:])+err)
for k in range(rate*end+1):
 i=k+rate*end
 assert G[0][i]+err>R('3.47e-18')
 g[k]=R(k)/rate+(G[1][i]+err)/(G[0][i]+err)
 g[-k]=-g[k]
g[0]=R(0)
def interval(lo,hi):return lo.union(hi)
def sq(lo,hi):
 v=interval(lo,hi)
 return v**2 if lo>0 or hi<0 else interval(R(0),max(abs(lo).upper(),abs(hi).upper())**2)
def risk(sl,sh,zz):
 result=R(0)
 for zl,zh,m in zz:
  yl=sl+zl; yh=sh+zh
  i=int(float((yl*rate).lower().floor())); j=int(float((yh*rate).upper().ceil()))
  assert -end*rate<=i<=j<=end*rate and R(i)/rate<=yl and yh<=R(j)/rate
  result+=m*sq(sl-g[j],sh-g[i])
 return result
def cells(l,h,n):
 for i in range(n):
  yield l+(h-l)*i/n,l+(h-l)*(i+1)/n
def noises(l,h,r):
 return [(u,v,Q(u)-Q(v)) for u,v in cells(R(l),R(h),(h-l)*r)]
def finite(X1,X2,zlo,nstep,move):
 zz=noises(zlo,8,nstep)
 M=R(0);N=R(0);W=R(0)
 for l,h,c in panels:
  L=max(R(X1),l);H=min(R(X2),h)
  if L>=H:continue
  for xl,xh in cells(L,H,192 if move else 24):
   sl=leg(c,(2*xl-l-h)/(h-l)); sh=leg(c,(2*xh-l-h)/(h-l))
   assert sl<sh and abs(sl)<37 and abs(sh)<37
   p=Q(xl/5)-Q(xh/5)
   assert p>0
   W+=p
   if move:M+=p*sq(sl-xh,sh-xl)/25
   N+=p*risk(sl,sh,zz)
 assert W.overlaps(Q(R(X1)/5)-Q(R(X2)/5))
 # (3*37 + 11 + 2|z|)^2 for |z|>8, per sign
 z=R(8);q=Q(z);f=phi(z)
 tail=(122**2+4)*q+(4*122+4*z)*f
 return 2*M,2*N,2*W*tail*(2 if move else 1)
_,N,tn=finite(-25,25,5,8,False)
M,E,te=finite(25,'39.5',-8,8,True)
x=R('39.5')
p=Q(x/5);m=5*phi(x/5);s=25*p+x*m
tx=2*((4*s+24*m+36*p)/25+2*(9*s+174*m+841*p)+8*p)
D=N+M+E+interval(R(0),tn+te+tx)
def out(t,v): print(t,v.lower().str(17),v.upper().str(17))
out('noise beyond 5, through 8',N)
out('source beyond 25, movement through 39.5',M)
out('source beyond 25, risk through 39.5',E)
out('sum of tail allowances',tn+te+tx)
out('delta',D)
# Both endpoints are independently checked in whole.py.
full=interval(R('.166922310095540647682618268095948'),R('.166922310095540647682618268095951'))
box=full-D
out('box',box)
assert box>R('.16689720') and box<R('.16689732')
assert N>R('24.86669e-6') and N<R('24.94782e-6')
event=(1-2*Q(R(5)))*2*(Q(R(5))-Q(R(8)))
assert R('6.5')**2*event<N and N<R('6.7')**2*event
assert M>R('.10015e-6') and M<R('.10358e-6')
assert E>R('.03036e-6') and E<R('.05478e-6')
assert tn+te+tx<R('.000150e-6')
assert D>R('.000024997') and D<R('.000025107')
print('k, linear test restricted and unrestricted')
p=1-2*Q(R(5));q=p-10*phi(R(5))
for k,digits in zip(map(R,['2','2.5','3','4','5','6','7','8']),[961509,961514,961516,961519,961520,961521,961521,961522]):
 a=1-1/(676*k**2)
 b=25*a*a/(1+25*a*a)
 assert digits<1000000*q*(25*k**2*(a-1)**2+p*b)<digits+1
 print(k.str(3), (q*(25*k**2*(a-1)**2+p*b)).str(14), (25*k**2*(a-1)**2+b).str(14))
print('universal high k test', (R(25)/26-25/(676**2*R(60))).str(18))
assert R(25)/26-25/(676**2*R(60))>R('.96153754')
print('PASS')
