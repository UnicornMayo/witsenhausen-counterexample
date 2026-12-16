"""Positive and negative parts of one receiver error at any departure contact.
Decimal inputs enclose exact rationals.
"""
import os
from flint import arb as A,ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=320
def a(x): return x if isinstance(x,A) else A(str(x))
def Q(x):return (x/A(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def show(*args):print(*[x.str(10) if isinstance(x,A) else x for x in args])
def J(x):
 if x==1:return A(1)
 return x*x*x.log()+(1-x*x)*(1-x).log()+x
grid=[A(i)/5 for i in range(1,6)]
layers=[(grid[0]**2,-A(4).log())]+[(y*y-x*x,(J(y)-J(x))/(y*y-x*x)) for x,y in zip(grid,grid[1:])]
for w,b in layers:
 show('layer mass, mean log odds',w,b)
 assert w>0 and a(-1.39)<b<a(2.6)
assert abs(sum(w for w,b in layers)-1)<A('1e-40') # identity by telescoping
def binary(x):
 j=a('4.03')
 assert a(3.16)<=x or abs(x-a(3.16))<A('1e-40')
 assert x<j and 4/x**2+4*a('5.327')/x**4<1
 return a('.7527')*x/j*((j*j-x*x)/8+a('5.327')*(1/(j*j)-1/(x*x))/2).exp()
def verify(m,c,S,R,d,b,back,out,l,lo,hi,C,parts):
 m,c,S,R,d,b,back,out,l,lo,hi,C=map(a,(m,c,S,R,d,b,back,out,l,lo,hi,C))
 # Ratios use the actual prefix of length c+r or its subset of length c+2.75
 odds=(q(m-c)/q(m+a('2.75'))-1).log()
 assert odds>b
 # products .040*4.40=.176 and .047*4.15=.19505 etc. checked rationally below
 assert lo-out>l and l>a(4.32)
 D0=lo+back
 def H(D,v):return D/2+(v-b)/D
 assert all(H(D0,v)>a('1.5') and A(1)/2-(v-b).max(0)/(D0*D0)>a('.45') for _,v in layers)
 assert a('4.32')*a('1.5')*a('.45')>2 and a('4.32')*a('1.5')>5
 def prior(t):
  D=t+back; u=t-out
  return u*u*(sum(w*Q(H(D,v)) for w,v in layers)-Q(l))
 P=prior(hi)
 K=a('.08')*(hi-a('2.75'))
 slack=4*C*(a('.268')-a('.7')*C)-K*K
 show('row',m,'log odds',odds,'least level height',H(D0,layers[0][1]),'left price',P,'near upper',a('.17')+C,'discriminant slack',slack)
 assert slack>0 and P>a('.17')+C+a('.002')
 # per endpoint, check decrease of both the chord upper and the binary lower in their own arguments
 assert 2*lo>d and d-lo<a('4.03')
 binary(a('3.16'))
 for i in range(parts):
  t=lo+(hi-lo)*i/parts
  t1=lo+(hi-lo)*(i+1)/parts
  B=binary(d-t)-a('.34')
  H0=a('.17')+a('.04')*t*(d-t)
  value=prior(t1)+B-H0
  show('block',t,t1,'prior, opposite, chord, slack',prior(t1),B,H0,value)
  assert value>a('.035')
from fractions import Fraction as F
for data in ['7.50 2.38 .047 4.15 8.06 1.88 .112 .196 4.33 4.53 5.10 .040 1',
             '12.60 2.08 .040 4.40 8.60 2.74 .084 .176 4.60 4.78 5.45 .053 5']:
 fields=data.split()
 m,c,S,R,d,b,back,out=map(F,fields[:8])
 assert S*R<=out and S*c<=back
 verify(*fields[:-1],int(fields[-1]))
print('PASS')
