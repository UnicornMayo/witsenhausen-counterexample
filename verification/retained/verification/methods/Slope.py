"""Direct scalar curvature tests on each occupied branch. Run via shared supervisor."""
import os, sys, flint
from flint import arb as R, ctx
assert __debug__
os.fstat(int(os.environ["WITS_SHARED_SLOT_FD"]))
ctx.prec=192
one=R(1)
half=one/2
phi=lambda t:(-t*t/2).exp()/(2*R.pi()).sqrt()
Q=lambda t:(t/R(2).sqrt()).erfc()/2
q=lambda t:Q(t/5)
delta=R('.00004')
def excess_variance(t):
    z=R(t)/5
    m=phi(z)/Q(z)
    return 25*(one+z*m-m*m)
def ratio(m,c,h):
    m,c,h=map(R,(m,c,h))
    return q(m+h)/(q(m-c)-q(m+h))
def report(name,x):
    print(name,x.str(11),flush=True)

def sides():
    # The same exact posterior quadratic is used on both exterior sides.
    w,d,c=map(R,('1.18','6.40','2.95'))
    assert (w/d)**2<R('.035') and (d+w)/d**2<R('.186')
    assert 1000-2*186-35>590 and 1000+2*186<1380
    assert d-(R('.27')/Q(R(2))).sqrt()>c
    # Integral of (.59 z^2 - 1.38) phi(z-c) on [-1,2].
    a,b=map(R,('.59','1.38'))
    middle=(a*(1+c*c)-b)*(Q(-one-c)-Q(2-c))
    middle+=a*((c-1)*phi(-one-c)-(c+2)*phi(2-c))
    report('signed middle integral against the shifted normal',middle)
    assert middle>R('.001')
    T=lambda z:z+2*z/(z*z-1)
    t=R('4.78')
    assert T(R(2))<d-w and T(t)<d-w and T(t)-t+2*w<3
    late=(t+3)*phi(t)+2*Q(t)
    report('uniform separated side loss for gaps at least 6.40',late)
    assert late<delta
    assert 4/(3*one.exp())<half
    assert 7*one/4+one/18+one/3>51*one/24
    assert 16*21<=15*(54-3) and 12**2*6<=15*(54+4)

def local(W,V):
    return (4+2*W*W)*V*(W*W).exp()
def exterior(W,r,L):
    E=(W*L).exp()
    M=[(E-1)/W]
    for j in range(1,5):
        M.append((L**j*E-j*M[-1])/W)
    I=sum(x*y for x,y in zip(M,(2,W,3*half+W*W,W,one/12)))
    small=r*phi(R(0))*(W*W/2).exp()*(half+I)
    N=(L**3+6*L+4*W*(L*L+3)+4*W*W*L)*phi(L)/4+(5*half+one/(L*L-1))*Q(L)
    return small+N

def test(name,v,r,D,L,lo,hi,gap):
    v,r,D,L,lo,hi,gap=map(R,(v,r,D,L,lo,hi,gap))
    cap=R('1.18')
    assert lo<hi and 1<L and one/3<D*lo<cap
    left=cap/D
    assert left<hi or left>hi
    for p in ([lo,left,hi] if left<hi else [lo,hi]):
        W=cap.min(D*p)
        value=R('.08')/p+local(W,v*p*p)+exterior(W,r,L)+delta
        report(name+' curvature margin at '+p.str(7),R('2.08')-value)
        assert value<R('2.08')-gap

def low():
    b=R('3.25')
    m=R('1e-17')
    assert R('1.5')*(4*R('.37')**2-2*m.log())<119
    assert R('.155')+R('.04')*R('.0403')*R('5.10')**2<R('.197')
    J=2*(134*b*phi(b)+(134-124*b*b)*Q(b))
    upper=2+(b*b-1)*R('.197')+J
    report('e second derivative upper',upper)
    assert upper<R('4.36')
    assert R('.08')/(R('.08')+upper)>R('.018')
def main():
    print(sys.version.split()[0],'python-flint',flint.__version__)
    assert R('.08')/(R('.08')+R(46)/45-3*R('.27'))<R('.274')
    for x,v in [('31.66','.546'),('40.09','.357')]:
        V=excess_variance(x)
        report('source variance at '+x,V)
        assert V<R(v)
    for m,c,h,r in [('35.10','3.44','2.20','.000386'),('35.10','3.44','3.75','.000033'),
                    ('43.76','3.59','2.20','.000049'),('43.76','3.59','4.15','.0000014')]:
        v=ratio(m,c,h)
        report('odds at '+m+'+'+h,v)
        assert v<R(r)
    assert q(R('32.52'))-q(R('38.81'))>R('1e-11')
    assert q(R('40.76'))-q(R('47.91'))>R('1e-17')
    sides()
    test('preliminary both','.546','.000386','9.50','3.20','.0403','.274','.010')
    test('fifth','.546','.000033','8.65','4.33','.03865','.0403','.00010')
    test('sixth','.357','.0000014','9.50','4.33','.03854','.0403','.00010')
    assert R('.03865')*R('8.65')<R('.34')
    assert R('.03854')*R('9.50')<R('.367')
    low()
    print('PASS endpoint curvature tests and common .018 lower slope')
if __name__=='__main__': main()
