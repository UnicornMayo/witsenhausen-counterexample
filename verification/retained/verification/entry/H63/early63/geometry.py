"""H63. Coordinates at the actual observation law, using exact decimals and Arb."""
import os
if not __debug__: raise RuntimeError('Enable assertions')
from flint import arb as A,ctx
from fractions import Fraction as F
ctx.prec=288
def r(x):return F(str(x))
def row(s):return tuple(map(F,s.split()))
def a(x):
 x=r(x)
 return A(x.numerator)/x.denominator
def q(t):return (a(t)/5/A(2).sqrt()).erfc()/2
def span(x,y):return (r(x),r(y))
def add(I,J):return (I[0]+J[0],I[1]+J[1])
def widen(I,x):return add(I,(-r(x),r(x)))
def subset(I,J):assert J[0]<=I[0]<=I[1]<=J[1],(I,J)
def decimal(x):return format(float(x),'.7g') # display only
def display(*intervals):return ' '.join('['+decimal(l)+','+decimal(h)+']' for l,h in intervals)
# Initial cap, occupancy, incoming distances from the switch inequality.
assert r(10.4)-r(5.7)<r(4.75) and r(11.65)-r(5.7)<6
assert r(5.7)*3>15 and 7<r(7.50)
assert r(7.5)-r(5.7)<=6 and r(7.5)-r(6.02)==r(1.48)
assert r(7.5)-r(7.35)==r(.15)
for data in ('5.70 7.70 2.38 4.19','6.02 7.35 2.54 4.04','5.10 8.06 2.08 4.36','5.45 8.60 2.28 4.61'):
 lo,hi,l,h=row(data)
 assert r(.038)*(lo-l)**2>r(.17)+r(.04)*l*l
 assert r(.038)*h*h>r(.17)+r(.04)*(hi-h)**2
assert r(.038)*r(4.75)**2>r(.17)+r(.04)*(r(8.60)-r(4.75))**2
assert r(.002)>r(.17)*r(.01176)
assert a(.17)-a(.002)/(1-(-a(.90)).exp())<a(.1667)
# Debit and eligibility of every true early launch.
assert r(5.70)-r(.039573)*r(4.19)>r(5.534)
assert (1-r(.039573))*r(5.70)-(r(.132)-r(.039573))*r(4.19)>r(5.08)
for data in ('4.19 4.00 .100 4.30 .85 3.90 8.40 4.53 4.10 8.40 .04619',
             '4.19 4.15 .110 4.59 1.20 4.10 9.30 4.75 4.52 8.68 .039573',
             '4.36 4.15 .135 4.67 1.20 4.10 9.30 4.78 4.52 8.68 .039573',
             '4.36 4.40 .135 4.96 1.20 4.10 9.30 4.96 4.72 9.30 .039609',
             '4.61 4.40 .135 4.96 1.20 4.10 9.30 4.96 4.72 9.30 .039609'):
 c,R,L,t0,W,G,H,t1,g,h,P=row(data)
 assert min(r(.59),L*c)+min(r(.59),L*R)<W
 assert t0-min(r(.59),L*R)>=G and c+R<=min(H,h)
 assert t1-r(.053)*R>g
 if c<=r(4.36):
  assert c*P<r(.201) and (c+R)*P<r(.386) and P<r(.047)
  if t1>r(4.53):assert P<r(.040)
 print('launch',data,'width',decimal((c+R)*P),'inward',decimal(c*P))
assert r(5.10)-r(.04619)*4>r(4.52)
assert r(4.19)+r(5.46)+r(4.40)<=r(14.51)
assert r(5.25)+r(5.10)>r(8.61)
for d,h,g in [(5.46,4.15,5.25),(5.10,4.15,4.89),(5.10,4.15,4.92),(5.45,4.40,5.27)]:
 assert r(d)-r(.039675)*r(h)>r(g)
assert r(8.06)-r(5.10)<r(3.16) and r(8.60)-r(5.45)<r(3.16)
assert r(23.26)-r(15.20)==r(8.06)
assert r(4.61)+r(4.40)==r(9.01) and r(9.01)*r(.039609)<r(.357)
assert r(.0405)<r(.04060) and r(.356)<r(.363501)
assert r(.00025439)*1<r(.002)<r(.00424)
print('PASS geometry order')
# Inward and outward radii about each fixed point in outward orientation.
o,j,m,n,p=range(5)
radius=row('.161 .167 .167 .175 .196')
c0,c1,c2,c3=map(row,('2.54 4.04','2.38 4.19','2.08 4.36','2.28 4.61'))
r1,r2,r3=map(row,('2.75 4.15','2.75 4.40','2.85 4.40'))
for i,(c,h,P) in enumerate([(c0,c0,.039573),(c0,c1,.039573),(c1,r1,.039675),(c2,r2,.039675),(c3,r3,.04060)]):
 length=add(c,h)
 d=max(h[1],c[1])
 assert r(P)*d<radius[i]
 assert r(.17)+r(.04)*r(P)*d*d<r(.21)
 if i!=p:
  subset(length,span(4.75,8.77))
  assert d<=r(4.4) and r(.039675)*r(8.77)<r(.348)
 else:
  subset(length,span(5.12,9.02))
  assert length[0]==r(5.13) and length[1]==r(9.01)
 print('panel',i,display(length),'fixed radius upper',decimal(r(P)*d))
subset(widen(span(0,1.48),radius[o]),span(-.162,1.65))
subset(widen(span(.15,3.5),radius[o]),span(-.012,3.67))
assert r(6.35)-r(3.50)==r(2.85) and r(6.02)-r(1.48)>r(2.85)
assert r(3.50)+r(7.35)==r(10.85)
assert r(7.50)+radius[j]<r(7.68) and r(7.50)-radius[m]>r(7.32)
assert r(5.70)-2*r(.167)>r(4.92)
bounds=['-.96 7.54 5.69 7.68 2.37 4.21 2.37 4.21 2.68 11.02 -.554 2.202',
        '5.20 15 4.92 8.42 2.21 4.36 1.90 4.54 7.32 19.09 .765 4.384',
        '10.25 19.35 4.92 8.42 2.58 4.32 1.90 4.54 12.42 23.44 1.747 5.765',
        '15.35 27.66 5.27 8.98 2.57 4.58 2.08 4.81 17.85 32.06 2.70 8.518']
def edge(i,I,J,xi,xj,dx,h,c,gap):
 d=widen(dx,radius[I]+radius[J])
 vals=[add(xi,h),(max(d[0],r(gap)),d[1]),widen(h,radius[I]),widen(c,radius[J]),widen(xj,radius[J])]
 print('type',i,'from',I,'to',J,display(*vals))
 B=row(bounds[i])
 for k,u in enumerate(vals):subset(u,B[2*k:2*k+2])
O=span(-3.5,3.5)
J=span(2.85,7.5)
M=span(7.5,15.2)
Ms=span(7.5,10.85)
N=add(M,span(5.10,8.06))
Ns=add(Ms,span(5.10,8.06))
P=add(N,span(5.45,8.60))
assert N==span(12.60,23.26) and P==span(18.05,31.86)
edge(0,o,j,O,J,span(6.02,7.35),c0,c0,4.92)
edge(0,o,m,O,Ms,span(6.02,7.35),c0,c0,4.92)
edge(1,j,m,J,M,span(5.70,7.70),c1,c1,4.92)
edge(1,m,n,Ms,Ns,span(5.10,8.06),r1,c2,4.92)
edge(2,m,n,M,N,span(5.10,8.06),r1,c2,4.92)
edge(3,n,p,N,P,span(5.45,8.60),r2,c3,5.27)
print('PASS both counts, all five location columns')
# Gaussian probabilities at adverse corners, no measured inputs from L61.
def ratio(t,h,k):return ((q(t-h)-q(t))/(q(t)-q(t+k))).log()
for i,s in enumerate(bounds):
 tl,th,*_,ll,lh=row(s)
 hl,hh=row('4.75 8.77')
 kl,kh=row('5.12 9.02') if i==3 else (hl,hh)
 lo,hi=ratio(tl,hl,kh),ratio(th,hh,kl)
 print('log ratio',i,lo.str(13),hi.str(13),'slacks',(lo-a(ll)).str(8),(a(lh)-hi).str(8))
 assert lo>a(ll) and hi<a(lh)
for left,y,H,floor in [(-7.54,19.35,4.75,'.00005'),(15.35,27.66,5.12,'8e-9')]:
 assert abs(r(left)+r(H)/2)<r(y)+r(H)/2
 M0=q(y)-q(r(y)+r(H))
 print('minimum mass exceeds',M0.str(13))
 assert M0>a(floor)
assert r(7.32)+r(2.21)==r(9.53)
assert r(8.77)/2==r(4.385)
assert r(18.05)+r(2.85)==r(20.90)
assert r(23.26)+r(4.4)==r(27.66)
assert r(2.28)+r(4.4)==r(6.68)
for z,h,R in [(20.90,5.12,'.020'),(27.66,6.68,'.00117')]:
 val=q(z)/(q(r(z)-r(h))-q(z))
 print('tail to measured upper',val.str(13))
 assert val<a(R)
assert q(23.26)/(q(20.98)-q(27.66))<a(.122)
assert r(2.85)-radius[p]>r(2.65) and r(4.40)+radius[p]<r(4.61)
assert r(4.40)*(1-r(.04060))>r(4.209)
assert r(4.96)-radius[p]>r(4.60)
assert 2*r(.75)*r(2.85)+r(.75)**2>r(4.25)
assert r(4.40)+25/r(20.90)<r(5.60)
assert r(.08)*max(r(.00117)*r(5.60),r(.020)*(r(5.60)-r(4.96)))<=r(.001024)
assert r(.08)*r(.020)*(r(5.60)+r(.75))<=r(.01016)
print('PASS log ratios, masses, ray pressure')
