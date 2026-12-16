"""Independent rational checks of polynomial signs in current S4.1, S5.1 and S5.2."""
from math import comb, factorial
from fractions import Fraction
from flint import fmpq, fmpq_mpoly_ctx
assert __debug__
def q(x):return fmpq(str(Fraction(str(x))))
F=fmpq_mpoly_ctx.get(('x','y'))
x,y=F.gens()
def coeff(p,i,j=0):return p.to_dict().get((i,j),q(0))
def expect(p,mean):
    moments=[1,mean]
    for j in range(1,p.degrees()[1]):
        moments.append(mean*moments[-1]+j*moments[-2])
    return sum(c*x**i*moments[j] for (i,j),c in p.to_dict().items())

# S4.1, x=t, y=z
t=x; z=y; u=x*x
b=(1-u/2)**2
p=(q(.52)+q(.06)*u)*t+(q(.49)+q(.09)*u)*z-q(.053)*z**3+q(.0017)*z**5
C10=1+t*z
C11=-b
C20=z
C21=3*t-b*z
d0=C10-C20*p
d1=C11-C21*p
P0=t*(2*p*C10-C20*p**2)+2*d0*d1/q(2.4)
P1=t*(2*p*C11-C21*p**2)+d1*d1/q(2.4)
Pm=d0*d0/q(2.4)
E=1+u+u**2/2+u**3/6+u**4/16
bound=2-q(.17)*(3+b)-(expect(P0,0)+expect(P1,-x)+E*expect(Pm,x))/u
assert 28800000000*bound==sum(v*u**i for i,v in enumerate([15902370960,-1969256340,-1346833060,-319673945,213663830,-46515897,-19079032,-14994887,-463250,-4335]))
assert bound(q(.59),0)>q(.5223) and bound(q(1.1),0)>q(.3888)
print("S4.1 risk derivative polynomial matched")

# S5.1
def b2(z):return (z*z-1)/2
def b3(z):return (z**3-3*z)/6
def b4(z):return (z**4-6*z*z+3)/24
def f(z,a):return b2(z)+a[0]*b3(z)+a[1]*b4(z)
def op(z,d,a):
    t=f(x,a)
    return d*t.derivative(0).compose(z,y)-t.derivative(0).derivative(0).compose(z,y)-(1+z*(d-z))*f(z,a)/2
a=q(.267)
vertices=[(a,a*a),(-a,a*a),(q(0),-a*a)]
d=q(5.8)+x
z=d/2+y
for a1 in vertices:
    for a2 in vertices:
        C=f(z,a1)*op(d-z,d,a2)+f(d-z,a2)*op(z,d,a1)
        def c(i,j):return factorial(i)*coeff(C,i,j)
        assert C.total_degree()<=10
        for i in range(11):
            for j,L in enumerate([5,55,2,1,.03,.001]):
                h=c(i,2*j)+(abs(c(i,2*j-1))+abs(c(i,2*j+1)))/2
                assert h<=q(L),(a1,a2,i,j,h,q(L))
def split(p):
    t=p
    v=x*0
    while t.degrees()[0]>0:
        i=t.degrees()[0]
        term=coeff(t,i)*x**(i-1)
        t-=x*term-term.derivative(0)
        v+=term
    assert p==t+x*v-v.derivative(0)
    return t(0,0),v
mu,W=split((x-1)**16)
min1=q(1000)
for vertex in vertices:
    r=f(x,vertex)
    rp=r.derivative(0)
    e,Q=split(rp*rp)
    for d,V in [(q(5.8),q(1.119)),(q(7.34),q(1.178))]:
        H=(d-x)*r*r/2-r*rp-Q
        P=(V-e)*sum((x*x/2)**j/factorial(j) for j in range(9))-q(.4)*(H+e*W/mu)
        for s in (q(-2.30),q(2.65)):
            vals=[coeff(P,j)*s**j/comb(16,j) for j in range(17)]
            for row in [vals,vals[::-1]]:
                while row:
                    min1=min(min1,row[0])
                    row=[a+b for a,b in zip(row,row[1:])]
assert min1>q(.004)
print('S5.1 all 9 ordered cross pairs and 24 diagonal tests passed')

# S5.2, using the Taylor expansion of (Y-c t)exp(X t - B t^2/2)
def test(X,Y,B,R=None):
    E=[1+0*x,X]
    for i in range(2,5):E.append((X*E[-1]-B*E[-2])/i)
    c=2-B
    f2,f3,f4=[Y*E[i]-c*E[i-1] for i in range(2,5)]
    D=f2-q(.936)*f3-q(.468)*B*B
    if R is None:R=(D+q(.125))/q(.855)
    t=q(.39)
    return R*((Y-c*t)*(4-X*t+B*t*t)+c*t)+4*Y*f4-c*t*(X*f3-B*f2)-B*t*(Y-c*t)*f3
min2=q(1000)
for B in (0,1):
    r=test(q(2.12)+3*x,q(2.12)+y,B)
    lower=q(.09)+9*y+x*(q(3.6)-19*x+q(2.35)*x*x+54*x**3)
    assert all(e>=0 for e in (r-lower).coeffs())
    for a0,w,k in [(q(2.9),q(.78),q(.85)),(q(3.2),q(1.055),q(.33))]:
        R=k*(1+a0*x)*(1+(a0*y)**2/2+(a0*y)**4/24)
        p=test(a0+x+y,a0+x-y,B,R)
        for base,s in [(q(1)/3,w),(q(1)/3,0),(q(2.65)-a0,-w),(q(2.65)-a0,0)]:
            h=p.compose(x,base+(s-base)*y)
            for i in range(h.degrees()[0]+1):
                value=q(0)
                for j in range(h.degrees()[1]+1):
                    value+=coeff(h,i,j)
                    min2=min(min2,value)
assert min2>q(.16)
print("S5.2 two allowances passed")
