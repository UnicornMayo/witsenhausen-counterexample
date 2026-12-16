"""Directed scalar certificates for the two successor estimates in Appendix E. Requires python-flint. No solver."""
from flint import arb as A,ctx
if not __debug__: raise RuntimeError('assertions required')
ctx.prec=240
def a(t):
    return t if isinstance(t,A) else A(str(t))
def row(s): return tuple(a(t) for t in s.split())
def show(*r): print(*(x.str(11) if isinstance(x,A) else x for x in r))
pi=A.pi()
def phi(x): return (-x*x/2).exp()/(2*pi).sqrt()
def Q(x): return (x/A(2).sqrt()).erfc()/2
def q(x): return Q(x/5)
def mean(x): return 5*phi(x/5)/q(x)-x
from Binary import binrisk
def test(fifth):
    wneg,w,V,J,j0,F,M0,psi,delta=row(".0313 .34 .000850 .000009 6.90 6.30 6.5e-11 .0213 .0077")
    # One exponential series for all four tests at the two measured endpoints.
    X=F*w
    third=(V*J).sqrt()
    C=1+V*F**2/2+third*F**3/6+J*(X.exp()-1-X-X**2/2-X**3/6)/w**4
    Cp=V*F+third*F**2/2+J*(X.exp()-1-X-X**2/2)/w**3
    assert C.log()<psi and Cp-delta*C<0 and F*delta<1 and 0<delta<w
    assert F-wneg>6 and 0<wneg<w
    assert a('.03866')*25/a('31.66')<wneg and 9*(a('.03866')*25/a('31.66'))**4<J
    assert a('.000817')<a('.00084')<V and a('.000008')<J
    assert a('7.3105')>j0 and a('7.80')>j0
    assert 25/a("31.66")**2<a(".025") and 0<a(".217")*a("1.70")<a(".975")
    # L, d below denote the intercepts. The trial is d+c*y.
    if fifth:
        L,h,d,c,p,W,tmin=row("9.025 .37 8.07 .217 .17 8.79 5.70")
        lo,hi,amin,amax=row("31.66 32.52 3.73 4.09")
        chi,U,b0,gain=row(".9967 .1468 .1175 .004")
        assert q(a("24.25"))-q(lo)>M0
        assert lo/25>a("1.26") and hi/25+1/lo<a("1.34")<1/c
        dl,du=row(".204 .24")
        assert a("8.99")-a("1.34")*dl>L-h and a("9.07")+a("1.34")*du<L+h
        assert d+c*(a("8.99")-L+a("1.26")*du)-a("4.39")>amin
        assert 27900+3946==31846
        correction=a(".025")*(a("31.846")-lo)
        topb=d+c*(a("9.07")-L-a("1.26")*dl)-a("3.946")
        assert topb+correction<amax
        assert tmin-a('.56')>a('4.39')
    else:
        L,h,d,c,p,W,tmin=row("12.47 .56 8.70 .19 .155 9.439 7.54")
        lo,hi,amin,amax=row("40.09 40.76 3.94 4.405")
        chi,U,b0,gain=row(".9974 .1647 .1337 .0015")
        u,v,l,T,zmin,zmax=row('35.894 35.906 31.966 31.979 4.20 4.70')
        def od(t,x):return (q(t)/q(x)-1).log()
        assert lo<u+zmin and v+zmax<hi and L-h<od(T,u+zmin) and od(l,v+zmax)<L+h
        assert (hi/25+1/lo)/(1-q(lo)/q(T))<a('1.70')<1/c
        assert d+c*(od(T,u+zmax)-L)-zmax>amin
        assert 35906+4200==40106 and c<a(".217")
        correction=a(".025")*(a("40.106")-lo)
        topb=d+c*(od(l,v+zmin)-L)-zmin
        assert topb+correction<amax
        assert q(T)-q(a('38.81'))>M0
        assert tmin-a('.56')>zmax and W<a('9.44')
    print("Successor",5 if fifth else 6)
    show("upper b plus centered excess adjustment, slack",topb,correction,amax-topb-correction)
    show("common prefix log moment and tilted-mean upper", C.log(),Cp/C)
    ratio=(-V/2).exp()*(1-delta/tmin)**2
    t=d+c*h+1
    ell=L+h-a('.75').log()
    H=t/2+ell/t
    assert tmin**2>2*ell and H+wneg<F and tmin>delta
    assert ratio>chi
    show("lower mean bound incl support, tilt and price factor",H+wneg,F,ratio)
    f,fd,fl=binrisk(d,L)
    m=d*d*(a('.5')-fl); M=d**3*(fd-1/d+d/4)
    show("single anchor f, G_d, G_L, m, M",f,fd,fl,m,M)
    dm=d-c*h; dp=d+c*h
    top=(a('9.688') if fifth else L+h)
    dp=d+c*(top-L)
    if fifth: assert c*fd+fl<0 and dp<a('8.214')
    assert dm>w and L-h>0 and j0>wneg and dm*j0>2
    assert top+psi<a('.18')*dm**2 and dp/2+(top+psi+a('3.125'))/dm<F and fl>0
    earlier=(V/2-dm*j0).exp()*(dm+j0)**2/M0
    small=(dp+wneg)**2*Q(dm-w)
    assert earlier+small<a('1e-10')
    trial=f*(h*abs(c*fd+fl)+psi*fl).exp()+a('1e-10')
    show("log allowance, remote, small observations, trial including persistence",psi,earlier,small,trial)
    dp=d+c*h
    assert trial<U

    eta,shift,kappa,r0=row('.75 1 .47 .56')
    sigma=A(1)/3
    assert W<dm+shift and dp+shift<W+a('.37')<10
    def second(y):return M+2*m*y+y*y
    def lower(t,y):return f*t/d*((d*d-t*t)/8+y/2+M/(2*d*d)-second(y)/(2*t*t)).exp()
    # A lower quadratic for the log ratio, tight near its minimum.
    for y in (-h,h):
        K=d+c*y+shift
        v=y-eta.log()
        assert second(v)>0
        left=tmin+c*(y-h)
        assert left>0
        t=d+c*y-a('.2')
        assert left<t<K
        def ratio(t):return eta*chi*lower(t,v)/(K-t)**2
        slope=1/t-t/4+second(v)/t**3+2/(K-t)
        curvature=2/(K-t)**2-1/t**2-A(1)/4-3*second(v)/t**4
        assert slope<0 and curvature>1 and ratio(left)>ratio(t)
        coeff=ratio(t)*(1-slope**2/2)
        show('offset, slope, curvature, left excess, coefficient',y,slope,curvature,ratio(left)-ratio(t),coeff)
        assert coeff>b0
    # For the second the minimum is at j=W, y=h.
    K=dp+shift
    assert 2/a('.37')>a('2.5') and 2*c/a('.37')>a('.5') and m>h
    assert second(-h)>0
    coeff=chi*lower(W,h)/(K-W)**2
    show('coefficient for B_1 at and beyond W', coeff)
    assert coeff>sigma
    # The universal inequality e''+4e>1.24 controls each low component.
    cosine=2-2*r0**2/3
    assert 2*r0<A.pi()/2 and 1-2*r0**2>0
    assert a('.31')*cosine*r0**2>a('.17')
    assert sigma*a('.37')**2<a('.047') and (a('.31')-a('.047'))*cosine>kappa
    show('risk at the radius, growth from a capped price',a('.31')*cosine*r0**2,(a('.31')-a('.047'))*cosine)
    alpha=1/(25+1/b0)
    beta=1/(25+1/kappa+1/sigma)
    assert alpha<beta<a('.04')
    s=(p/(4*(beta-alpha))).sqrt()
    show('two quadratic coefficients and common crossing',alpha,beta,s)
    # One excess law at lo bounds the centered law at every actual cut.
    m1=mean(lo)
    m2=25-lo*m1
    def truncated(v):
        surv=q(lo+v)/q(lo)
        r=mean(lo+v)
        return v-m1+surv*r,v*v-2*v*m1+m2-surv*(25-(lo+v)*r)
    for u in (amin,amax):
        R=u+shift
        assert R>s
        _,A2=truncated(R)
        B1,B2=truncated(R-s)
        val=beta*A2-(beta-alpha)*(B2+2*s*B1)
        val-=a('.04')*(u*u-2*u*m1+m2)+U
        show('cut, shifted displacement endpoint, gain',lo,u,val)
        assert val>gain
    if fifth:
        assert 4*gain/p>a('.094') and p-4*gain<a('.1557') and 170-4*4==154
    else:
        assert 4*gain/p>a('.038') and p-4*gain<a('.14934') and 15500-4*150==14900
    assert W-tmin<a('3.16') and (p/a('.04')).sqrt()<a('3.60')
    show("conditional mass lower, risk upper",4*gain/p,p-4*gain)
for fifth in [True,False]: test(fifth)
print('PASS two outer occupation tests, common crossing and two expectations under one excess law per switch.')

