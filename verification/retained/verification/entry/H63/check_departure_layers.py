"""H59. Directed ten-box proof for preliminary departures and radii.
Positive arguments displayed as decimal strings enclose exact decimal inputs.
"""
import os
from flint import arb as A,ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=320
def a(x):return x if isinstance(x,A) else A(str(x))
def Q(x):return (x/A(2).sqrt()).erfc()/2
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def q(x):return Q(x/5)
def g(x):return phi(x/5)/5
def J(x):return A(1) if x==1 else x*x*x.log()+(1-x*x)*(1-x).log()+x
def F(x):return A(0) if x==1 else x*x.log()+(1-x)*(1-x).log()
def show(*args):print(*[x.str(10) if isinstance(x,A) else x for x in args])
def oracle(m,c,p,L,l,T,r,R,tau):
 z=(R+tau).max(l).min(T)
 cost=p+a(.04)*z*(2*R-z)+a(.08)*tau*(z-R)
 if tau==0 and cost<0:return -cost,0
 M=q(m-c)-q(m+r)
 drift=L*(m*(q(m-c)-q(m))-25*(g(m-c)-g(m)))/M
 V=L*L*((25+m*m)*(q(m-c)-q(m+R))+25*((-m-c)*g(m-c)+(m-R)*g(m+R)))/M
 D=T+drift;B=(M/q(m+r)).log()-(V-drift*drift).max(0)/2
 assert D>T and M>0 and V>0 and B>0
 for j in range(2,6):
  v=A(j)/10
  y=D/2+((v/(1-v)).log()-B)/D
  if y>a(.55) and y*v*(l-a(.22))>1:break
 else:
  assert j==5 and y<a('.72')
  y=a('.72');B=D*D/2-D*y
 if not y<l:return A(-8),2
 x=T-y
 h=m-25*x*L
 k=(a(12.5)*(x*L)**2-m*x*L).exp()
 P=k*(q(h)-q(h+R))
 E=L*(25*k*(g(h)-g(h+R))-h*P)/(P+q(m-c)-q(m))
 E=E*a(1.025)
 if not (0<E<a(.22) and x*E<1 and (L*c+E)*(-x*L*c-(L*c)**2/2).exp()>=E):return A(-7),3
 u=l-E
 assert y*u*v>1 and y>a('.55') and u*v>2*tau
 b=tau/u
 value=(v*v-2*b*v)*Q(y)+tau*v*v*phi(y)
 for i in range(j,10):
  x=A(i)/10;z=A(i+1)/10
  w=z*z-x*x
  r0=w-2*b*(z-x)
  Y=D/2+((J(z)-J(x)-2*b*(F(z)-F(x)))/r0-B)/D
  assert Y>a(".55") and r0>0 and tau*w<a(".31")*r0
  value+=r0*Q(Y)+tau*w*phi(Y)
 s=u*u*(value-Q(l)-tau*phi(l))-cost-(a(.043) if tau>0 else A(0))
 return s,4
rows="""7.50 2.38 .11 .100 3.16 4.30 2.20 4.00 .20
7.50 2.38 .11 .053 4.30 4.53 2.20 4.00 .20
10.40 2.38 .13 .110 3.16 4.59 2.20 4.15 .20
10.40 2.38 .13 .053 4.59 4.75 2.20 4.15 .20
11.65 2.08 .17 .135 3.16 4.67 2.20 4.15 .20
11.65 2.08 .17 .053 4.67 4.78 2.20 4.15 .20
15.20 2.08 .17 .135 3.16 4.96 2.20 4.40 .20
7.50 2.38 .11 .047 4.53 6.40 2.20 2.75 0
10.40 2.08 .17 .040 4.75 6.40 2.20 2.75 0
18.05 2.28 .17 .135 4.96 6.40 2.20 2.85 0"""

def negative():
 tau=a('.2')
 h=A(4)
 g0=g(a('31.86'))
 assert g0>a('1e-11')
 assert 2*A(10).log()*11+a('7.6')**2<14**2
 integral=tau*tau*(1+tau**2+3*tau**4+15*tau**6/(1-tau*tau*h*h)+Q(h))
 integral+=2*tau*(14*Q(h)+2*phi(h))
 d=A(5)
 moments=[Q(d),phi(d),Q(d)+d*phi(d),(2+d*d)*phi(d)]
 integral+=sum(c*(tau*moments[i+1]-moments[i]) for i,c in enumerate([196,56,4]))
 assert integral<a('.043')
 assert a('.17')+a('.04')*a('6.40')*(2*a('2.85')-a('6.40'))<0
 assert a('1.025')*(1-a('.22')**2/2)>1
 show('source density lower, negative budget',g0,integral)
negative()
def verify(i,t,T,s,R):
 assert i<=16
 w,h=oracle(m,c,p,L,t,T,s,R,tau)
 if w>a('.001'):
  return (1,int(h==0),i,w)
 if T-t>a('.34')*(R-s):
  x=(T+t)/2
  h0=verify(i+1,t,x,s,R)
  h1=verify(i+1,x,T,s,R)
 else:
  x=(s+R)/2
  h0=verify(i+1,t,T,s,x)
  h1=verify(i+1,t,T,x,R)
 return (h0[0]+h1[0],h0[1]+h1[1],max(h0[2],h1[2]),h0[3].min(h1[3]))
count=0
for line in rows.splitlines():
 m,c,p,L,l,T,r,R,tau=map(a,line.split())
 assert l<T and r<R
 total,ordinary,depth,margin=verify(0,l,T,r,R)
 show('row',line,'leaves, by negative price, max depth, slack',total,ordinary,depth,margin)
 count+=total
assert count==160
print('PASS',count,'leaves')
