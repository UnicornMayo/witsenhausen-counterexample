"""Continuous scalar inputs, using the common Gaussian overlap on the mask bands."""
from os import environ
from functools import lru_cache
from flint import arb as R,ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=192
a,b,c,C,e=map(R,['.04','.31','.34','.48','.0005'])
def phi(y):return (-y*y/2).exp()/(2*R.pi()).sqrt()
def tail(z):return (z/R(2).sqrt()).erfc()/2
def require(title,items,minimum):
    result=items[0]
    for x in items: result=result.min(x)
    print(title,len(items),result.str(11),'>',minimum)
    assert result>R(minimum)

from pathlib import Path
import sys
sys.path.insert(0,environ['SIGNALING_ROOT'])
from binary_overlap import overlap

@lru_cache(None)
def bands(g,j):
    d=R(g)/100
    edges=[-600,-300,-290,-270,-250,-220,220,250,270,290,300,1000] if j>0 else [-600,1000]
    mask=[100,99,97,85,45,10,45,85,97,99,100] if j>0 else [100]
    out=[]
    for l,h,w in zip(edges[:-1],edges[1:],mask,strict=True):
        a=R(abs(j)*w)/100
        x,y=R(l)/100,R(h)/100
        out.append(overlap(d,x,y,a,R(1)))
    return out

def tangent(l,h,j,t):
    # Distances in hundredths. Return affine function in same unit.
    assert l<=t<=h and l<h
    height=slope=R(0)
    for x,y in zip(bands(l,j),bands(h,j),strict=True):
        u=(y/x).log()/(h-l)
        v=x*((t-l)*u).exp()
        height+=v
        slope+=u*v
    return lambda r:height+(r-t)*slope,slope*100

# Last row of the mask and C are disjoint types.
labels=[*range(13),14,16,20,24,22,26,30,34,40,44,48,52,54,56,58,60,62,64,68]
alpha=[3624,3580,3528,3466,3347,3200,3050,2770,2460,2200,1980,1780,1070,1070,1070]
def upper(n):return R(labels[min(n+1,16 if n<17 else 31)])/200
def debit(j,n):
    if j>0: assert n<17
    return abs(j)*(R('.12') if n<17 and j<0 else upper(n))
# For the stronger cap use the same unmasked equal-weight bound as
# in Pair.py. In thousandths the line is 1984-360d, clipped at 820.
def level(n):return int(n>16)+int(n>20)
for n in range(32):
    j=level(n)
    assert labels[min(n+1,16 if n<17 else 31)]*5 <= 124+108*j
    if j==0:assert 120<=124
assert 2*1984-2*124-18*180==480 and 6*18==108
assert 180-3*6-1>8*20
print('PASS high cap by a single equal-weight estimate and common reach four')

# Equal weights suffice through 4.23 for A and through 4 for active C
# at the respective base radii. For larger A radii use one masked line.
assert all(5*labels[n+1]<=200 for n in range(17,21))
assert 820-200>480 and 360>150
assert 198400-360*423-12000>34000 and 198400-360*400-20000>34000
assert 198400-360*380-12000>48000
z,s=tangent(380,480,7,455)
assert s<R('-.25') and z(480)>R('.667')
assert 667+250*480//100>1865==340+250*610//100 and 250>150
assert 250*28==7000
print('PASS single masked tangent, value at 4.80 and slope',z(480).str(11),s.str(11))
if environ.get('SIGNALING_EXTENDED')=='1':
    B=[607]*9+[443]*8+[333]*4+[205]*11
    radius=[497]*7+[483]*2+[469]*2+[448]*2+[436]*4+[404]*4+[0]*11
    offset=[445]*9+[435]*8+[400]*4+[0]*11
    first=[
        [(425,312,8),(485,485,8),(515,500,4),(545,530,4),(570,545,4)],
        [(420,420,-2),(475,475,-2),(525,475,-1)],
        [(385,385,-2),(455,420,-1),(495,455,-1)],
        [(320,320,-1),(345,320,-1),(385,365,-1),(415,400,-1),(445,430,-1),(460,445,-1)]]
    for intercept,data in zip([607,443,333,205],first,strict=True):
        margins=[]
        l=200
        for h,t,j in data:
            z,s=tangent(l,h,j,t)
            for n in range(32):
                if B[n]!=intercept:continue
                # Test endpoints of both clipped target pieces exactly in units 1/1800.
                zero=7200+5*intercept
                top=zero-2400
                for x in [18*l,18*h,zero,top]:
                    if 18*l<=x<=min(18*h,zero):
                        margins.append(z(R(x)/18)-debit(j,n)-R(min(2400,zero-x))/5000)
            l=h
        assert 18*l>=zero
        require('wall '+str(intercept),margins,'.00005')
    inner=[];outer=[];fall=[]
    for n,j in enumerate([8]*7+[7]*4+[6]*2+[-2]*8):
        l=405 if n<=16 else 375
        h=radius[n]
        inner.extend([sum(bands(g,-2))-debit(-2,n) for g in [200,l]])
        z,s=tangent(l,h,j,h)
        outer.append(z(h)-debit(j,n))
        fall.append(-s)
    require('second near',inner,'.497')
    require('second far',outer,'.347')
    require('second slopes',fall,'.235')
    # The two-label test follows by addition. All H are multiples of five.
    assert all(H%5==0 and H<=445 and 18*max(400,H)//5-bn <= (1123 if H else 1235)
               for H,bn in zip(offset,B,strict=True))
    assert 1123+1235+18<=2400 and 2*445<=5*179
    print('PASS label reach by addition and closed Gaussian moments',bands.cache_info())

from fractions import Fraction as F
from math import factorial,comb
assert __debug__
def mul(f,g):
    r=[F(0)]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            r[i+j]+=x*y
    return r
def plus(*args):
    return [sum(x[i] for x in args if i<len(x)) for i in range(max(map(len,args)))]
def forcing(lam,c,n=12):
    z=lam-1
    A=[F(1),1+z]
    B=[F(0),F(1)]
    for i in range(2,n+1):
        for r in (A,B):
            r.append((z+4*i-3)*r[-1]-(2*i-2)*(2*i-3)*r[-2])
    v=4*z*B[-1]/A[-1]-2
    print('Hermite lower',lam,n,v,float(v))
    assert v>c
def short(j,A,lam,force,k):
    p=F(j,200)
    p0=min(p,F('.31'))
    tau=F(A,100000)
    r=[1,0,k]
    s=[1-25*tau,0,k]
    y=[p-p0]+[(force/lam-p)*(-1)**(i+1)*lam**i/factorial(2*i) for i in range(1,5)]
    y[1]-=F('.0005')
    P=plus(mul(mul(r,s),y),mul([0,0,-(F('.48')-p0)*k],s),mul([0,-tau],r))
    assert len(P)==9 and force>lam*p and s[0]>0
    if P[0]==0:P=P[1:]
    n=8
    b=[sum(v*F(9,4)**i*comb(n-i,h-i) for i,v in enumerate(P) if i<=h) for h in range(n+1)]
    assert b[0]>0 and min(b[3:])>0
    h=F(1,20)
    d=sum((i-1)*v*h**(i-2) for i,v in enumerate(b) if i>=2)
    c=b[1]-sum((i-2)*v*h**(i-1) for i,v in enumerate(b) if i>=3)
    gap=4*d*b[0]-min(c,0)**2
    print('tangent',j,lam,float(min(b[3:])),float(gap))
    assert gap>F('.00021') and min(b[3:])>F('.00039')

for low,high,lam,force,k in [(11,17,4,'1.24','.25'),(17,22,'3.5','1.149','.25'),
                              (22,28,3,'1.031','.0625'),(28,34,3,'1.031',0)]:
    lam,force,rk=map(F,[lam,force,k])
    forcing(lam,force)
    assert force>lam*high/100 and 9*lam/4<=9
    k=R(k)
    far=[]
    for j,A in zip(labels[17:],alpha,strict=True):
        if not 2*low<=j<=2*high:continue
        p=R(j)/200
        p0=p.min(b)
        tau=R(A)/100000
        assert tau<a and tau>0
        short(j,A,lam,force,rk)
        den=1+k*R('1.5')**4
        slope=tau/(den-tau/a)+e
        far.extend([R('.696')-p-C+(C-p0)/den-R('2.25')*slope,R('.2784')-4*slope])
    print('PASS stationary tangent on the whole interval',lam)
    require('stationary far',far,'0')

# Both cases at the jump and through offset 4, using direct transcendental values.
assert 2*R('.76')*R('.01')>R('.112')**2 and R('.112')<R('.15')*R('.76')
assert a*R('3.6')**2>C and c+4*a>C and R('1.56')*2<R.pi()
for h,limit in [(R('3.5'),R('.42')),(R(4),C)]:
    for j,t in zip(labels[17:],alpha,strict=True):
        assert (R(j)/200).min(b)+h*h*t/100000>limit
    u=R('.00183')
    assert a*a/(R('1.0195')-R('2.3')/16)<u
    assert -a*u*R('1.4')**2/(a-u)>-R('.005')
    assert a*h*h-u*(h+R('1.4'))**2>limit

p=R('.11')
assert b-(b-p)*(2*b).cos()+((b-p)*(2*b).sin())**2/a>C
assert 2*(b-p)*(2*b).sin()**2>a and 2*(b-p)*R('1.44').sin()>c
assert 4*a*C<c*c and 4*(48-31)**2==34**2
v,u,h=map(R,['.36','.205','.25'])
assert 2*(2*v).tan()>R('1.68')
assert R('.04')*R('3.65')**2-R('.00183')*R('5.05')**2>C
assert 1-7*a*R('3.65')+7*R('.00183')*R('5.05')>0
for x in [R(0),R('.12')]:
    V=R('5.05')-R('3.5')*x
    f=lambda d:x+(R('1.072')+2*x-R('.77')*d)*d*d
    g=lambda d:x+2*a*V*(d-u)+(R('1.0195')+3*x)*u*u-R('2.3')*u**4-a*d*d
    assert f(h)-g(h)>R('.0005')
    assert (R('2.144')+4*x-R('2.31')*h)*h>2*a*(V-h)
    assert R('2.144')+4*x+2*a>R('4.62')*v
    assert f(v)<b
    for d in [v,R('.46')]:
        assert f(v)-g(v)+(R('1.68')*(b-f(v))-2*a*(V-v))*(d-v)>R('.003')
print('PASS contact transition and source prices')
