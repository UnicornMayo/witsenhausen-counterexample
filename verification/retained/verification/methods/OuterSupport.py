"""Finite tests for the contact inequalities on both outer branches."""
from flint import arb as A,ctx
from fractions import Fraction
from os import environ,fstat
from pathlib import Path
from hashlib import sha256
assert __debug__
fstat(int(environ['WITS_SHARED_SLOT_FD']))
ctx.prec=192
print('OuterSupport',sha256(Path(__file__).read_bytes()).hexdigest(),ctx.prec)
def r(x):return A(str(x))
def row(s):return tuple(map(A,s.split()))
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x):return (x/A(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def show(*xx):print(*[x.str(12) if isinstance(x,A) else x for x in xx],flush=True)

# Prefix centered on the fourth group or on the measured fifth group.
b,Y,H0,beta,cap,L=row('.44 .78 1.25 1.14 .03 6')
# Successor.py certifies the common tilted prior using the first four moments.
assert r('.0077')<cap and L+r('.0313')<r('6.30')
assert r('.000850')/2+r('.000015')<r('.001')
assert r('8.71664')-r('.001')>r('8.71')
x=r('35.894')+r('4.45')
F=(q(r('31.979'))/q(x)).log()-r('.001')
Fp=phi(x/5)/5/q(x)
assert F>r('12.322') and r('1.637')<Fp<r('1.64')
assert F+Fp/4>r('12.731')
assert 12731*10-164*(470-420)==119110 and r('11.911')>r('11.91')
show('fifth log odds, derivative and tangent at 4.70',F,Fp,F+Fp/4)
assert b*Y*r('2.95')>1 and 1-b-(1-b).log()<beta
logit=(b/(1-b)).log()
assert Y+(beta-logit)/r('2.95')<H0
for t in row('3.13 8.80'):
    assert t/2+(r('12.731')-logit)/t<L

# Both initial gap tests precede the same preliminary slope calculation.
for x,inner,t0,t,B,goal in [row('31.66 .24 6.64 7.31 8.71 .233'),
                            row('40.09 .34 7.55 8.10 11.91 .212')]:
    H=t/2+(beta-B)/t
    lower=(t-cap)**2*Q(H)
    show('initial offset, final offset, risk lower',t0,t,lower)
    assert t0/2+(beta-B)/t0>2 and t0-cap>2 and t0<t
    assert (t0-cap)*(t0/2+(beta-B)/t0)*(r('.5')+(B-beta)/t0**2)>4
    assert lower>goal>r('.197') and t-inner>7
    if x<40:
        assert 664-24==640 and 3166+344==3510
    else:
        assert t0-inner>r('6.40') and x+r('3.59')>r('35.10')

# The conditional likelihood via Jensen on the part of a measured branch
# from m-c to a proposed first cut m+j.
for m,c,h,B,b0 in [row('35.10 3.44 3.75 10.2602 10.24'),
                   row('43.76 3.59 4.15 13.8066 13.78')]:
    def odds(x):return (q(m-c)/q(m+x)-1).log()
    assert odds(r('2.2'))>7 and odds(h)>B>b0+r('.02')
    assert ((m+h)/25+1/(m+h))/(1-r(-7).exp())<r('1.95')
    show('length, lower log odds',h,odds(h))
assert r('.0403')*r('4.15')<r('.18') and r('.0403')*r('5.10')<r('.21')
assert r('.39')**2/8<r('.02')
assert 313-18==295
# Follow the same likelihood threshold to j=J or t=t1. Old divided
# margins are retained everywhere. The only high-H support is at u.
t0,z,a,c=row('3.13 2.80 .04 .08')
k0=r('2.95')
fixed=c*(t0**2*k0/r('3.90')-r('.57')*r('4.70'))-2*r('.174')
assert fixed>0 and r('1.95')*phi(r('2.17'))<c
show('fixed likelihood derivative lower',fixed)
def edge(inputs):
    J,B,lam,e,d,P,t1,rho,old=row(inputs)
    j,_,l,eps,delta,p,_,margin,_=map(Fraction,inputs.split())
    assert B-lam*J>beta and 0<=l<=Fraction('1.95')
    assert p+margin<=Fraction('.174') and 0<j<=Fraction('4.70')
    assert 0<=eps<=Fraction('.18') and delta>=0 and 2*eps+delta<=Fraction('.57')
    assert rho>(t1-e)*old
    def U(t):return P+t*(2*J-t)/25
    def H(t):return (t+d)/2-(B-beta)/(t+d)
    if t1>8:assert U(t1)<0 and t1>J
    assert H(t1)>r('2.17')
    low=(t0-e)**2*Q(H0)-U(t0)-rho
    assert low>0 and 2*(t0-e)*Q(H0)>c*(J-t0)
    assert (H0**2+2*(B-beta)).sqrt()>4
    assert 1-(e+d)/(4+H0)>r('.90') and r('.90')*4*H0>4
    u=t1.min(z+(z*z+2*(B-beta)).sqrt()-d)
    h=H(u);k=u-e
    assert u>t0 and h>H0
    G=k*k*Q(h)-U(u)-rho
    slope=2*k*Q(h)-k*k*phi(h)*(1-h/(u+d))+c*(u-J)
    assert slope>0 or H(t1)<z
    check=G-slope.max(0)**2/r('.16')
    assert check>0
    show('J, low interval margin, u, G, slope, convex margin',J,low,u,G,slope,check)
edge('3.75 10.24 1.95 .18 .21 .156 8.80 .018 .0017')
edge('4.15 13.78 1.95 .18 .21 .156 8.80 .018 .0017')
edge('4.20 11.911 1.64 .03 0 .092 8.80 .018 .00096')
edge('4.70 12.731 1.64 .03 0 .092 7.55 .055 .0069')
edge('4.39 8.71 0 .03 0 .025 6.64 .040 .0035')

# The provisional endpoint itself is the only population tested.
a=r('.04')
assert r('8.65')-r('4.57')>r('3.75')
assert r('4.65')+r('.056')>r('4.70') and r('8.65')-r('3.94')>r('4.70')
assert r('8.65')*r('.03866')<r('.34')
assert r('7.55')-r('.34')>7 and r('8.070')-r('.24')-r('.0313')>7
assert r('9.439')-r('7.54')<r('3.16')
assert r('35.894')+r('8.10')>r('43.99')>r('43.76')
assert r('35.894')+r('4.20')>r('40.09')
assert r('35.906')+r('4.70')<r('40.76')
def fifth_lower(j):
    return a*(j*j-r('.03866')*((r('8.65')-r('.73'))**2+r('.546')))+r('.087')
show('terminal lower bounds at 4.70 and 4.20',fifth_lower(r('4.70')),fifth_lower(r('4.20')))
assert fifth_lower(r('4.70'))>r('.872')>a*r('4.66')**2
assert fifth_lower(r('4.20'))>r('.67314')>r('.155')+a*r('3.59')**2

assert r('.155')+a*r('.0403')*r('5.10')**2<r('.197')
# Retained movement estimates and conditional moments in E.3 to E.7.
for d0,g0,p0,c,C,h0 in [row('8.79 5.70 .025 3.44 4.57 .6298'),
                         row('9.44 7.55 .092 3.59 5.10 .67314')]:
    assert d0-g0<r('3.16')
    assert r('.155')+a*c*c<h0 and r('.038')*C.min(r('4.75'))**2>p0+a*(d0-C)**2
assert r('.007')+a*r('3.946')**2>r('.6298')
for slope,x,u,V,M3,M4 in [row('.03866 31.66 .0313 .000981 .000094 .000009'),row('.03854 40.09 .0241 .000581 .000045 .0000031')]:
    a0=25*slope/x
    assert a0<u and a0*a0<V and 3*a0**3<M3 and 9*a0**4<M4
show('width through the entire fifth measurement',r('8.65')*r('.03866'))
print('PASS two outer entries, cut, both lengths and handoff')
