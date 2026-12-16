"""Independent Gaussian checks for the late continuation. Decimal inputs are exact."""
import os
if not __debug__ or not os.getenv("WITS_SHARED_SLOT_FD"): raise RuntimeError('supervised with assertions only')
from flint import arb as A,ctx
ctx.prec=272
def a(x): return x if isinstance(x,A) else A(str(x))
def row(s): return tuple(map(a,s.split()))
pi=A.pi()
def phi(t):return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t):return (t/A(2).sqrt()).erfc()/2
def q(t):return Q(t/5)
def g(t):return phi(t/5)/5
def show(*arg):print(*[x.str(12) if isinstance(x,A) else x for x in arg])
def sigmoid(t):return 1/(1+(-t).exp())

from math import factorial
def I(x,y):return a(x).union(a(y))
def err(x):return A(0,a(x))
def shape(radius,lo,hi,m3lo,m3hi,m4):
    return [radius,A(0),I(lo,hi)/10**6,I(m3lo,m3hi)/10**6,I(0,m4)/10**6,radius*I(0,m4)/10**6]
def tilt(t,mm):
    r=mm[0]
    def herm(x):
        out=[A(1),x]
        for j in range(2,7):out.append((x*out[-1]-out[-2])/j)
        return out
    h=herm(t)
    rem=herm(t-r)
    top=(t*r).upper().exp()*abs(r).upper()**2*mm[4]
    B=1+sum(h[i]*mm[i] for i in range(2,6))+top*rem[6]
    C=sum(h[i-1]*mm[i] for i in range(2,6))+top*rem[5]
    B=B.intersection(I(.999,1000))
    assert B>0
    return B,(C/B).intersection(r)
def post(x,d,L,mm,nn,M,dr,rback,front):
    # Current at 0, previous at -d.
    C,v=tilt(x,mm)
    B,g=tilt(x+d,nn)
    B=(L-d*(x+d/2)).exp()*B
    assert C>0 and B>0
    prob=(1/(1+C.upper()/B.lower())).union(1/(1+C.lower()/B.upper()))
    G=v+(g-d-v)*prob
    lo,hi=G.lower(),G.upper()
    p=abs(G).upper()
    def extra(dist,y,r):
        t=((y-p)+((y+p)**2+4).sqrt())/2
        t=t.max(dist)
        return (r*(p+t)*(t*(y-t/2)).exp()/(C.lower()+B.lower())).upper()
    lb=lo-extra(rback,-x,1/M)
    ub=hi+extra(dr,x,front)
    return lb.union(ub).intersection(x+err((x*x-2*M.log()+a('.001')).sqrt().upper()))
def test(label,d,L,mm,nn,M,dr,rback,front,sites):
    step=96
    sums=[(A(0),A(0)) for _ in sites]
    for i in range(-9*step,9*step+1):
        x=A(i)/step;G=post(x,d,L,mm,nn,M,dr,rback,front)
        for j,t in enumerate(sites):
            p,f=sums[j]
            y=x-t;w=phi(y)/step;dist=t-G
            sums[j]=p+w*dist*dist,f+w*dist*(2+y*dist)
    for t,(p,f) in zip(sites,sums):
        p+=err('1e-8');f+=err('1e-8')
        show(label,t,p.lower(),p.upper(),f.lower(),f.upper())
        if label==5:
            P=p+a('.04')*t*t-a('.08')*t*a('4.47191')
            F=f+a('.08')*(t-a('4.47191'))
            show('profile',P.lower(),P.upper(),F.lower(),F.upper())
            assert P>a('.0171') and P<a('.01945') and abs(F)<a('.010') and p<a('.104')
        elif t==0:assert p<a('.11') and f<0
        elif t<a('.2'):assert p<a('.27') and f>0
        elif t<a('.28'):assert p>a('.103') and p<a('.1115') and f>a('.330') and f<a('.38')
        else:assert f>a('.376')
a4=shape(I('-.030','.24'),808,850,40,48,8)
a5=shape(I('-.0313','.34'),0,981,-94,94,9)
a6=shape(I('-.0241','.367'),0,581,-45,45,4)
test(5,I('8.070','8.079023'),I('9.0149','9.0360'),a5,a4,a('6.5e-11'),a('8.09'),a('15.1'),a('.000009'),row('.24'))
test(6,I('8.708','8.710'),I('12.3775','12.3786'),a6,a5,a('1e-17'),A(0),a('16'),a('.00000029'),row('0 .13 .25 .30'))

# Finite rectangle quadrature and infinite tails
eta=a('.060');A0=a('9.006');M=a('1e-17');v=a('.001')
mass=M*(-(A0*A0+v)/2).exp()
far=(-A(128)).exp()/mass
assert far<a('1e-19') and (16*eta).cos()-2*far>a('.56')
assert A0+(16+16*far)/a('.56')<50
bound=(51*(2+10*51)+51**2)*(eta**2/2).exp()
assert bound<30000
b=a('8.7')
mom=[Q(b),phi(b)]
for k in (2,3):mom.append((k-1)*mom[k-2]+b**(k-1)*phi(b))
from flint import arb_poly as poly
X=poly([0,1]);R=2*X+11
tail=2*sum(c*mom[k] for k,c in enumerate(R*R+R*(2+X*R)))
quad=2*bound/((2*pi*96*eta).exp()-1)+4*eta*bound*phi(b)+tail
show('contour',mass,far,tail,quad)
assert quad<a('1e-8')
assert a('.34')*a('17.8')<a('1000').log()
assert q(a('40.09'))/a('6.5e-11')<a('.000009')
assert a('9.02546627')-a('.01051')-a('.000035')>a('9.0149')
assert a('9.02546627')+a('.01051')<a('9.0360')
print('PASS full posterior. Last row conditional on sixth coordinate box.')
