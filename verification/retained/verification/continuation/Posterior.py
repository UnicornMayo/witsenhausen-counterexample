"""Directed checks for the prefix, curvature and slope bounds of Appendix E."""
from flint import arb as R, ctx
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
ctx.prec=192
def row(st): return list(map(R,st.split()))
def phi(x):return (-x*x/2).exp()/(2*R.pi()).sqrt()
def Q(x):return (x/R(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def odds(x,d):return q(x)/q(x+d)-1
def show(*args):print(*(x.str(11) if isinstance(x,R) else x for x in args),flush=True)
a,c,one,two=row('.04 .08 1 2')
def prefix():
    l,w,V,J,F,psi,delta,M,gap=row('.0313 .34 .00085 .000009 6.30 .0213 .0077 6.5e-11 6.90')
    z=F*w; t=(V*J).sqrt()
    A=1+V*F**2/2+t*F**3/6+J*(z.exp()-1-z-z*z/2-z**3/6)/w**4
    B=V*F+t*F**2/2+J*(z.exp()-1-z-z*z/2)/w**3
    assert 0<l<w and F*delta<1 and B<delta*A and A.log()<psi and F-l>6
    assert q(R('24.25'))-q(R('31.66'))>M and q(R('32.06'))-q(R('38.81'))>M
    assert R('7.3105')>gap and R('8.054')-R('.24')>gap
    show('common log moment and upper tilt mean',A.log(),B/A)
    for st in ['9.025 .37 8.07 .217 9.688 5.70 .9967','12.47 .56 8.70 .19 13.03 7.54 .9974']:
        L,y,d,k,top,t0,chi=row(st)
        Dm,Dp=d-k*y,d+k*(top-L)
        ell=L+y-R('.75').log()
        T=d+k*y+1
        lower=(-V/2).exp()*(1-delta/t0)**2
        assert t0*t0>2*ell and T/2+ell/T+l<F and lower>chi
        assert Dm>w and Dm*gap>2 and top+psi<R('.18')*Dm**2
        mu=Dp/2+(top+psi+R('3.125'))/Dm
        earlier=(V/2-Dm*gap).exp()*(Dm+gap)**2/M
        debit=earlier+(Dp+l)**2*Q(Dm-w)
        assert mu<F and debit<R('1e-10')
        show('prefix: L*, lower factor, upper mean, remote errors',L,lower,mu,debit)
def curvature():
    W,gap,e,rise,b=row('1.18 6.40 .27 2.95 4.78')
    assert c/(c+R(46)/45-3*e)<R('.274')
    assert gap-(e/Q(two)).sqrt()>rise
    assert (W/gap)**2<R('.035') and (gap+W)/gap**2<R('.186')
    assert 1000-35-186*5//2==500 and 186<24*8
    m=rise-phi(rise-2)/Q(rise-2)
    assert m>R('1.44') and R('1.44')**2/2>R('1.024')
    T=lambda z:z+2*z/(z*z-1)
    assert T(two)<gap-W and T(b)<gap-W and T(b)-b+2*W<3
    late=(b+3)*phi(b)+2*Q(b)
    assert late<R('.00004') and 4/(3*one.exp())<one/2
    show('separated side: mean lower, tail upper',m,late)
    for st in ['31.66 .546','40.09 .357']:
        x,v=row(st)
        h=phi(x/5)/q(x)
        var=25*(1+x*h/5-h*h)
        assert var<v
        show('source start and conditional variance',x,var)
def slope(st):
    X,H,D,V,L,lo,hi,rr,margin0=row(st)
    r=1/odds(X,H)
    W0=R('1.18')
    condition=H*(X+H)/25-(W0*(W0+L)+2)
    assert 0<r<rr and condition>0 and 0<H<D and L>1 and 0<lo<hi
    show('minimum length, odds, hazard slack',H,r,condition)
    points=[lo,hi]
    for t in (W0/D,W0/H):
        assert t<lo or t>hi or lo<t<hi
        if lo<t<hi:points.append(t)
    for p in points:
        w=(D*p).min(W0); t=(H*p).min(W0)
        j=(4+2*w*w)*V*p*p*(w*w).exp()
        N=(L**3+6*L+4*w*(L**2+3)+4*w*w*L)*phi(L)/4+(R('2.5')+1/(L*L-1))*Q(L)
        def cost(t):
            E=(t*L).exp()
            m=[(E-1)/t]
            for i in range(1,5):m.append((E*L**i-i*m[-1])/t)
            co=[R('3.125'),t,R('1.25')+t*t,t,R('.125')]
            return r*phi(R(0))*(t*t/2).exp()*(R('.5')+sum(c*x for c,x in zip(co,m)))
        def margin(z):return R('2.08')-R('.08')/p-j-cost(z)-N-R('.00004')
        assert margin(t)>margin0
        show('p, full width, width at minimum length, margin, unpaired margin',p,w,t,margin(t),margin(w))
        if X<32 and H>7 and p< R('.039'):assert margin(w)<R('-.00011')

prefix()
curvature()
for st in ['31.66 5.64 9.50 .546 3.20 .0403 .274 .000386 .034',
           '31.66 7.19 8.65 .546 4.33 .03865 .0403 .000033 .0011',
           '40.09 7.74 9.50 .357 4.33 .03854 .0403 .0000014 .00025']:
    slope(st)
assert q(R('32.52'))-q(R('38.81'))>R('1e-11') and q(R('40.71'))-q(R('47.91'))>R('1e-17')
b=R('3.25')
assert R('1.5')*(4*R('.37')**2-2*R('1e-17').log())<119
upper=2+(b*b-1)*R('.197')+2*(134*b*phi(b)+(134-124*b*b)*Q(b))
assert upper<R('4.36') and c/(c+upper)>R('.018')
print('PASS both prefix inputs, curvature and slopes.')
