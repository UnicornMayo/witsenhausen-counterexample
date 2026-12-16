"""K36 geometry and moments with the L24 remote comparison, separately priced."""
from binary import *
from fractions import Fraction as Fr
def r(x):return R(x.numerator)/x.denominator if isinstance(x,Fr) else n(x)
a=n(".04"); B=n(".03655"); multiple=n(".984")
def ratio(t,h):return (q(t-h)/q(t)-1).log()
def geometry():
    for t in (n("4.4"),n("9.6")):
        for l in (n("1.25"),n("8.70")):
            U=n(".076")*((n(".5")-(n("3.03")+n(".19")*l)/t+l/t**2).max(R(0))+n("1.17")/t**2)
            assert U<1-multiple
    assert ratio(n("19.35"),n("8.51"))<n("5.63")
    assert ratio(n("27.70"),n("8.76"))<n("8.53")
    w=n("7.98");l=n("8.53")
    assert w*w/16-n(".75")-(n(".5")+1/w**2)*(l*l+p*p)/w**2>0
    assert 1/w-w/4+(l*l+p*p)/w**3<0
    assert n(".5")-l/w**2>1/w
    assert w/4-1/w>n("1.8") and n("8.81")+1/n("1.8")<n("9.60")
    assert n(".91")+n(".111")/n(".08")<n("5.93")
    # Optimize over radius first. Compare at the change from an interior
    # maximum to the radius cap, and use increasing differences thereafter.
    R0=n("5.93"); delta=R0*(a-B)/a; split=n(".78"); end=n(".91")
    assert 0<delta<split<p/4 and split<p/(2*R(3).sqrt())<end
    def need(x):return B*R0**2-a*(R0-x)**2
    for j,b,x in [(4,n(".257"),delta),(3,n(".290"),split)]:
        t=R(j).sqrt()
        margin=b*(1-(t*x).cos())-need(x)
        slope=b*t*(t*x).sin()-2*a*(R0-x)
        show("curvature",R(j),margin,slope)
        assert margin>0 and slope>0
    assert n(".290")>need(end)
def integrated(t,z,d,U,K,A,G,W):
    v1,v2=moments(t)
    def sq(v):return (v-z)**2-2*(v-z)*v1+v2
    def over(u):
        if u>=0:
            y=t+u
            return ((25+y*y)*q(y)-25*y*den(y))/q(t)
        assert u<0
        return v2-2*v1*u+u*u
    b=W-z-G/(2*B)
    # Q(v) = high polynomial - unconstrained distant polynomial.
    l=n(".34")+a*(K-z)**2-A-B*(W-z)**2
    m=2*B*(W-z)-2*a*(K-z)
    assert m>0
    assert A+B*(W-K)**2<n(".34")
    deb=R(0)
    if l<0:
        x=2*(-l)/(m+(m*m-4*l*(a-B)).sqrt())
        deb=-l-m*v1-(a-B)*v2
        deb+=(a-B)*over(x)+(m+2*(a-B)*x)*(25*den(t+x)-(t+x)*q(t+x))/q(t)
    else:assert l>=0
    total=A+B*(sq(W)-over(b))-deb-a*sq(d)-U
    return total
def remote(T,d):
    def debit(w,x):
        n=d+w;z=n/2-x.log()/n
        assert z>3 and n-z>3
        return n*n*x*Q(n-z)+(n*n-4*n*z+4*z*z+4)*Q(z)+(4*n-4*z)*phi(z)
    y=debit(r('5.04'),1/q(T))
    z=debit(r('4.68'),q(T-r('14.51'))/q(T))+debit(r('8.40'),1/q(T))
    return y.max(z)
