"""Gaussian risk at two signals, using the common reciprocal polynomial."""
from flint import arb as A,ctx
from os import environ,fstat
from pathlib import Path
from hashlib import sha256
from Binary import binrisk
assert __debug__
fstat(int(environ['WITS_SHARED_SLOT_FD']))
ctx.prec=192
print('Pair',sha256(Path(__file__).read_bytes()).hexdigest(),ctx.prec)
def r(x):return A(str(x))
def row(s):return tuple(map(A,s.split()))
def show(*xx):print(*[x.str(12) if isinstance(x,A) else x for x in xx],flush=True)

def check(xs,lower,j=1):
    for d,y in zip(xs,lower,strict=True):
        f=binrisk(d,A(j).log())[0]
        assert f>y
        show("two-signal price, weights",j,1,"distance",d,"price",f)
x,y,z=row('1.5 2 3.6')
b=r('.696')
Q=row('.6966 .8991 .6971')
check([x,y,z],Q)
assert min(Q)>b and Q[1]>b*r('.2').exp()
assert b>A(92)/135 and x*A(3).sqrt()<A.pi()

# The exact cost dominates each log chord on its own interval.
knots=(A(97)/30,)+row('3.60 4 4.30 4.75 5 6')
lower=row('.8225 .6971 .5487 .4417 .3013 .2368 .0747')
check(knots,lower)
u,v=A(47)/30,A(8)/30
lines=[(r('1.984'),r('.36')),(u,v)]
assert Q[1]>r('.82') and lower[0]>r('.82')
assert u-v*r('3.16')<r('.82')
assert 30*(1984-820)==360*97
for i,(x,y) in enumerate(zip(knots,knots[1:])):
    m=(lower[i]/lower[i+1]).log()/(y-x)
    assert m>0
    gaps=[b*x-a+b/m*(1+(m*lower[i]/b).log()) for a,b in lines]
    show("two affine margins",x,y,*gaps)
    assert gaps[0]>r('.0021') and gaps[1]>r('.00027')
assert all(a-b*6<0 for a,b in lines)
for p,H in (row('.17 2.20'),row('.13 2.38')):
    assert u-2*p-(v+r('.08')*H)**2/r('.16')>r('.00097')
assert r('.82')>r('1.95')-r('.36')*r('3.16')
assert r('3.90')-r('.36')*r('7.70')>r('1.12')>3*r('.17')+r('.04')*r('3.85')**2
assert 940-8*92==3*68

if environ.get('SIGNALING_EXTENDED')=='1':
    def R(x):return r('.684')+x*(r('8.80')-x)/25
    x,l=row('1.52 3.16')
    check((x,l),[R(y)+r('.00295') for y in (x,l)],3)
    assert 2/l**2>r('.08')/R(x)+((r('8.80')-2*x)/(25*R(x)))**2
print('PASS equal-weight endpoints, two lines and three actions')

