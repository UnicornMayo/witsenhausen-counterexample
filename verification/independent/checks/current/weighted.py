"""Independent interval proof of the weighted site integral in current S3.1.
No package imports are used. Run with assertions enabled and python-flint 0.9.0.

Write s=|y|, x=t(y-t/2), rho=1/(1+exp(5-y^2)),
U=t(y-t/2)G(x), Lambda=1-rho+t^2[(y-t/2)^2 F(x)-1/2-(5.7-16t)rho],
where F(x) and G(x) integrate exp(xu) on [0,1] against 1-u and 1.
Both increase, including through x=0. The finite check integrates
U^2/(t Lambda) against the standard normal, using upper bounds on each
cell and the Gaussian mass of the cell.

For 0<t<=.0005 and s<=4 we have Lambda>=.90(1-rho), |x|<.0021,
(y-t/2)^2 <= 1.01 y^2 + .000007, G(x)^2<=1.01. The integral on this
part is below .04 since integral_0^4 y^2 exp(y^2/2) dy <= 4 exp(8)
by parts, and the same bound controls integral_0^4 exp(y^2/2) dy.
For 4<=s<=.1/t we have |x|<=.101, F(x)>.48, and
Lambda>=.99 exp(5-s^2)+.09 t^2 s^2, U^2<=1.2 t^2 s^2.
Putting w=exp(-s^2/2)/s, |dw/ds|=(1+s^-2)exp(-s^2/2), this part is
bounded by twice 1.2 phi(0) times the integral over w>0 of
t/(.99 exp(5)w^2+.09 t^2). This is below .42.

When t>=.0005 and s>=8, or t<=.0005 and s>=.1/t, one has s>=8 and
1/t <= 260s. The quantity exp(x)-1-x is at least exp(-7.77t)-1+7.77t
by |x|>=7.77t, hence Lambda/t^2>=7.77^2 F(-7.77*.46)-6.2>5.
Also U^2<=1.06 t^2 s^2 exp(.92s). Both tails combined are thus bounded
by 2 phi(0) (1.06*260/5) times integral_8^infty s^3 exp(-.38s^2) ds,
below 1e-6. Together these estimates give positivity of Lambda and
integral U^2 phi/Lambda < .52 t on 0<t<=.46.
"""
from flint import arb,ctx
ctx.prec=150
def a(s):return arb(str(s))
def F(x):
    if x.is_zero():return arb(1)/2
    return (x.expm1()-x)/(x*x)
def G(x):
    if x.is_zero():return arb(1)
    return x.expm1()/x
def cdf(x):return (x/arb(2).sqrt()).erfc()/2
def hi(x,y):return max(x.upper(),y.upper())
def lo(x,y):return min(x.lower(),y.lower())
def check(step,rate):
    cells=[]
    for k in range(-8*step,8*step):
        y0,y1=arb(k)/step,arb(k+1)/step
        m=cdf(y0)-cdf(y1)
        rho0=1/(1+(5-y0*y0).exp())
        rho1=1/(1+(5-y1*y1).exp())
        rhomin,rhomax=lo(rho0,rho1),hi(rho0,rho1)
        cells.append((y0,y1,m,rhomin,rhomax))
    count=0
    low=a('.0005')
    largest=arb(0)
    while low<a('.46'):
        high=lo(a('.46')+a('1e-20'),low*rate)
        total=arb(0)
        for y0,y1,m,rhomin,rhomax in cells:
            u,v=y0-high/2,y1-low/2
            lo2=lo(u*u,v*v) if u*v>0 else arb(0)
            hi2=hi(u*u,v*v)
            x0,x1=lo(u*low,u*high),hi(v*low,v*high)
            # f(x)=(exp(x)-1-x)/x^2 and g(x)=(exp(x)-1)/x are increasing
            # by their integral representations.
            if x0.contains(0):assert abs(x0)<a("1e-8")
            if x1.contains(0):assert abs(x1)<a("1e-8")
            f=F(x0) if not x0.contains(0) else a('.49999')
            g=G(x1) if not x1.contains(0) else a('1.00001')
            c=a(5.7)-16*low
            B=lo2*f-a(.5)-hi(c*rhomin,c*rhomax)
            den=1-rhomax+lo(low*low*B,high*high*B)
            assert den>0,(low,y0,den)
            total+=m*high*hi2*g*g/den
        count+=1
        assert total<a('.5199')
        if total>largest:
            largest=total
            where=low
        low=high
    assert low>a(".46")
    print('cells',count,len(cells),'largest upper',largest.str(10),'at',where.str(8))
    assert largest<a('.5199')
def tails():
    t=a(".0005")
    p=(2*arb.pi()).rsqrt()
    assert a("6.2")*t*t*(1+arb(11).exp())<a(".1")
    assert G(a(".0021"))**2<a("1.01")
    assert a("1.010007")*a("1.01")*t*(1+8*p*arb(3).exp())/a(".90")<a(".04")
    assert F(a("-.101"))>a(".48")
    assert G(a(".101"))**2*(1+t/8)**2<a("1.2")
    assert a(".48")*(1-t/8)**2-a("6.2")/16>a(".09")
    assert 1/(1+arb(-11).exp())>a(".99")
    assert a("1.2")*p*arb.pi()/(a(".99")*arb(5).exp()*a(".09")).sqrt()<a(".42")
    assert a("7.77")**2*F(-a("7.77")*a(".46"))-a("6.2")>5
    assert (1+a(".23")/8)**2<a("1.06")
    b=a(".38")
    assert 2*p*a("1.06")*260/5*(1+64*b)*(-64*b).exp()/(2*b**2)<a("1e-6")
    print("tails and t near zero passed")
if __name__=='__main__':
    assert __debug__
    tails()
    check(50,a('1.012'))
