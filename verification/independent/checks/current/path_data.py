"""Generate the current Appendix C integer data independently. Write to stdout.
With a Path.py path as one argument, compare that program's arrays afterwards.
"""
import sys, math
from fractions import Fraction as F
import flint
from flint import arb,ctx
ctx.prec=190
assert __debug__
S=2_000_000_000
def floor(x):
    a=(S*x).floor().unique_fmpz()
    assert a is not None
    return int(a)
def A(x):
    if isinstance(x,F):return arb(x.numerator)/x.denominator
    return arb(x)
def Phi(x):
    return (-x/arb(2).sqrt()).erfc()/2
def phi(x):
    return (-x*x/2).exp()/(2*arb.pi()).sqrt()
def hat(i):
    z=A(i)/400
    total=A(0)
    for s in (1,-1):
        if i==1600 and s==1:continue
        u=z+A(s)/400
        total+=(1+s*i)*s*(Phi(u)-Phi(z))+400*(phi(u)-phi(z))
    return floor(total)
marks=list(range(25))+list(range(22,67,4))+[68]
def mass(i,n):
    z=A(i)/100
    r=(A(706 if n<25 else 560)-7*marks[n])/1000
    return floor(Phi(z+r)-Phi(z-r))
data=[[hat(i) for i in range(1601)]]+[[mass(i,n) for i in range(481)] for n in range(38)]
def gain(q,r,t,v,scale):
    # Maximize v*x-q*x^2+r*x^3 at both ends and the smaller stationary root.
    def val(x):return x*(v-x*(q-r*x))
    best=max(F(0),val(t))
    v0=-((-best*S)//scale)
    d=q*q-3*r*v
    if d>0:
        m=math.isqrt(d)
        if m*m==d:
            x=F(q-m,3*r)
            if 0<x<t:v0=max(v0,-((-val(x)*S)//scale))
        else:
            x=(q-A(d).sqrt())/(3*r)
            if 0<x<A(t):v0=max(v0,-floor(-val(x)/scale))
            else:assert x<0 or x>A(t)
    return v0
for n,m in enumerate(marks):
    if n<25:
        row=[gain(2078+57*m,1040+160*m,F(23,50),i,2000) for i in range(865)]
    else:
        r=1031-15*m
        row=[i*i*(S//160000)+min(31*S//100,m*(S//200)-gain(240+3*r,r,F(9,5),6*i,6000)) for i in range(321)]
    data.append(row)
for k in range(72,160):
    d=A(k)/20
    eta=A(1)/20
    ps=max(1+2/(d-eta),(d+eta)/4-2/(d+eta))
    alpha=(11*(1+ps)**2-10)/32000
    for n in range(-32,33):
        y=A(n)/12
        u=y+d/2
        full=A(20000)/(20001*12)*d*d*(-alpha-11*y*y/12800).exp()*phi(u)
        data.append([floor(full/(1+(5-u*u).exp())),floor(full)])
for row in data:print(*row)
if len(sys.argv)>1:
    import runpy,contextlib,io
    with contextlib.redirect_stdout(io.StringIO()):
        P=runpy.run_path(sys.argv[1])
        other=P['source']()+P['prices']()+[list(pair) for k in range(72,160) for pair in P['samples'](k)]
    assert data==other
    print('Matched',sum(map(len,data)),'integers',file=sys.stderr)
