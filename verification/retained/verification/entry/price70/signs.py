"""Small independent signed-kernel and final pricing tests. Uses no trial files."""
from flint import arb as R,ctx
import os
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=190
def v(x):return R(str(x))
def phi(x):return (-x*x/2).exp()/(2*R.pi()).sqrt()
def Q(x):return (x/R(2).sqrt()).erfc()/2
def show(tag,*x):print(tag,*(a.str(13) for a in x),flush=True)
r,T,l,h=map(v,['.21','1.6','3.27','4.08'])
P=1-2*Q(T);M=P-2*T*phi(T)
beta=v('6.2')
assert all(2*d*(v('3.8')-d/4-T-2*r)>beta for d in [l,h])
z=(-beta).exp(); F=1+2*z/(1-z)
V=r**2+2*(2*h+r)**2*z*(1+z)/(1-z)**3
J0=(P-3*r**2*M/2)/F
J1=3*M*(-r*r*T*T/2).exp()/(2*F)
C=2+1/(T*T-r*r)
q0=1+C-M-C*P
q1=1+(M+C*P)/2
assert V<v('.331') and r+V.sqrt()<T and q0>0
show('P, M, J0, J1, V, tail constants',P,M,J0,J1,V,q0,q1)
b=v('.9')
for u in [v(0),4*r**2]:
    lower=2*b*(J0+J1*u)-((b**2+(2*b+1+V)*r**2)*P+r**2*(q0+q1*u))*(r*r/2+u).exp()
    bound=(-r*r).exp()*lower
    show('tangent in the window, u and nK',u,bound)
    assert bound>v('.609')
# Distant signs. Entropy against an exponentially decreasing reference.
d=2*l;b=v('1.4')
c=b*r+(((b-v('1.16'))*l).tanh()).log()*(-1)
z=b+((h+b)**2+2*r*h+r**2+2*c).sqrt()
assert z<v('7.2') and 2*(d-r)-v('7.2')>v('5.4')
assert (v('7.2')+R(2).sqrt()/v('5.4'))**2<56 and 2*(d-r)**2>61
# Adjacent signs. Work directly with the normalized overlap.
assert 2*h*v('1.16')<v('9.47')<(d-2*r)**2/2
assert v('.1')*phi(v(0))>v('.039') and 3*h+2*r<13
B=v('1.58')/l
assert l/(l-r)*(1-(1-B).sqrt())**2<v('.085')
assert 2*(h+r)<v('11.4')
w=v('9.47')
z=(w-v('5.70')*d).exp()
e=2*(r**2+w-v('6.12')**2+(l+r)**2+v('1.57')**2).exp()/v('.039')*(1+z)/(1-z)**3
assert e<v('.0001') and 169*e/(1-e)<v('.02')
assert (v('1.085')+v('1.58')**2)/(1-e)<v('1.09')+v('1.58')**2
assert 4/(l-r)<v('1.31') and 1/(4*(l-r)**2)<v('.027')
for y in [l,v('3.968')]:
    for u in [v(0),r]:
        q=v('1.25')*y-v('3.59')
        margin=2*(y-r+u)**2-3-(y+r+u)**2-v('.047')-(2+v('1.31')*u)*(v('1.09')+(q+u)**2)
        show('adjacent corner, lower on 2K/(xI)',y,u,margin)
        assert margin>v('.89')
show('distant bound at 4.08, adjacent remote mass',b+((h+b)**2+2*r*h+r**2+2*c).sqrt(),e)
print('PASS common new-mass kernel at radius .21')
assert v('.16692231009554017380')-v('3.303e-16')>v('.1669223100955398')
print('PASS endpoint arithmetic')
