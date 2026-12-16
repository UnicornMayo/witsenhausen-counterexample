"""One-sided error and the three-to-one binary price at early departures."""
from fractions import Fraction
from hashlib import sha256
from os import environ, fstat
from pathlib import Path
from flint import arb as R, ctx
assert __debug__
fstat(int(environ['WITS_SHARED_SLOT_FD']))
ctx.prec=192
print("Far",sha256(Path(__file__).read_bytes()).hexdigest(),ctx.prec)
def row(s):
    return tuple(map(R,s.split()))
def phi(z):
    return (-z*z/2).exp()/(2*R.pi()).sqrt()
def Q(z):
    return (z/R(2).sqrt()).erfc()/2

def q(x):
    return Q(x/5)
def gamma(x):
    return phi(x/5)/5

if environ.get('SIGNALING_EXTENDED')=='1':
    from Binary import binrisk
    for y in row('3.16 3.82'):
        lb=binrisk(y,R(3).log())[0]
        assert lb>R('1.02')*(R('.46')*(R('3.82')-y)).exp()
        print('binary endpoint',y.str(6),lb.str(12))

def check(line):
    m,c,L,r,cap,ell,p,B,goal,low,K=row(line)
    data=list(map(Fraction,line.split()))
    assert Fraction('.08')*(data[6]-Fraction('2.75'))==data[10]
    assert data[4]-data[5]<=Fraction('3.82') and data[4]-data[6]<Fraction('3.16')
    assert ell>cap/2 and ell>R('3.16') and p>ell
    # Use the earlier-population estimate in the entry supplement.
    b=R('.04')
    x=R('3.5')
    M=q(m-c)-q(m+R('2.75'))
    delta=L*(m*(q(m-c)-q(m))-25*(gamma(m-c)-gamma(m)))/M
    V=L*L*((25+m*m)*(q(m-c)-q(m+r))
            +25*((-m-c)*gamma(m-c)+(m-r)*gamma(m+r)))/M
    odds=(M/q(m+R('2.75'))).log()-(V-b*b).max(0)/2
    assert M>0 and 0<delta<b and V>0 and odds>B
    y=m-25*x*L
    k=(R('12.5')*(x*L)**2-m*x*L).exp()
    m0=k*(q(y)-q(y+r))
    m1=25*k*(gamma(y)-gamma(y+r))-y*m0
    eps=R('1.025')*L*m1/(m0+q(m-c)-q(m))
    assert 0<eps<b and x*eps<1 and (L*c+eps)*(-x*L*c-(L*c)**2/2).exp()>eps
    assert R('1.025')*(1-R('.22')**2/2)>1
    beta=R('.8')-R('.8').log()
    assert B>beta
    def price(t):
        U,D=t-b,t+b
        Y=D/2-(B+R(4).log())/D
        H=D/2-(B-beta)/D
        assert Y>R('1.50') and Y*U/5>1 and t-Y<x and H<ell
        d=R(1)/2+(B-beta)/(D*D)
        assert U*H*d>5
        value=U**2*(Q(H)-Q(ell))
        der=2*U*(Q(H)-Q(ell))-U**2*phi(H)*d
        return value,der
    left,der=price(ell)
    right,_=price(p)
    assert right>goal and left>low and der>R('-.44')
    assert R('.46')*R('1.02')>R('.44')
    gap=low+R('1.02')-R('.68')-ell*(cap-ell)/25
    assert gap>R('.058')
    print('drift, retained log odds, bias',*(x.str(11) for x in (delta,odds,eps)))
    print('P(p), P(ell), derivative at ell, long-contact margin',
          *(x.str(12) for x in (right,left,der,gap)))

check('7.50 2.38 .047 4.15 8.06 4.53 5.10 1.88 .2077 .36 .188')
check('12.60 2.08 .040 4.40 8.60 4.78 5.45 2.74 .219 .449 .216')
print('PASS both early departures including unused ties')
