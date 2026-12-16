"""Fixed scalar implications, complementary to Successor.py, I62 and Slope.py."""
from hashlib import sha256
from pathlib import Path
from os import environ
from flint import arb, ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in environ
ctx.prec=192
def f(x): return x if isinstance(x,arb) else arb(str(x))
def r(t):return tuple(map(arb,t.split()))
def Q(x):return (x/arb(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def show(*z):print(*(x.str(13) if isinstance(x,arb) else x for x in z),flush=True)
print('Propagation',sha256(Path(__file__).read_bytes()).hexdigest(),ctx.prec)
a,A=f('.04'),f('.08')
# Price a constant suffix from the measured mean, even at a censored cut.
def persistence():
    from Binary import binrisk
    assert f('7.3105')>f('6.90') and f('8.070')-f('.24')>f('7.80')
    assert f('.00824')+a*f('4.39')**2>a*f('4.40')**2
    assert f('.872')>a*f('4.66')**2
    assert q(f('24.25'))-q(f('31.66'))>f('6e-7')
    cap=f('.27')*q(f('27.72'))/f('6e-7')
    assert cap<f('.00675') and f('.079')+a*f('4.39')**2<f('.850')
    show('fourth censoring debit',cap)
    for i,line in enumerate((
        '9.025 .37 8.07 .217 6.30 .0213 .1468 .147 3.76 4.40 .79 31.66 .020',
        '12.47 .56 8.70 .19 6.30 .0213 .1647 .165 4.07 4.66 .62 40.594 .011')):
        L,h,d,c,F,ps,B,U,upper,s,sigma,X,aim=r(line)
        dm=d-c*h
        _,Gd,GL=binrisk(d,L)
        assert 0<GL<f('.50')
        if not i:
            assert f('31.66')<f('27.75')+f('4.15')
            assert f('27.90')+f('4.611')<f('32.52')
            assert f('31.66')/25>f('1.26') and f('32.52')/25+1/f('31.66')<f('1.34')<1/c
            Lmax,dp=r('9.688 8.214')
            assert f('8.99')+f('1.26')*f('.24')>f('9.29')>L
            assert f('9.07')+f('1.34')*(f('4.611')-f('4.15'))<Lmax
            assert d+c*(Lmax-L)<dp and c*Gd+GL<0
            # b decreases with T-mu at fixed fourth mass. At 4.39, L<9.3916.
            L0=f('9.07')+f('1.34')*f('.24')
            assert d+c*(L0-L)-f('4.39')<upper
            assert d-f('4.611')>sigma
        else:
            assert 35894+4700==40594 and 31979+8650==40629
            Lmax=(q(f('31.966'))/q(f('40.629'))-1).log()
            dp=d+c*(Lmax-L)
            assert (q(f('31.979'))/q(X)-1).log()>L-h and Lmax<L+h
            assert dm-f('4.74')>sigma and dp-f('4.70')<upper
            assert f('40.629')-f('35.894')<f('4.74')
            show('fifth provisional endpoint, log ratio and trial displacement upper',Lmax,dp-f('4.70'))
        assert Lmax+ps<f('.18')*dm*dm and dp/2+(Lmax+ps+f('3.125'))/dm<F
        assert dm-f('.34')>f('7.3') and dp+f('.032')<9
        price=B  # same envelope verified for occupation and persistence in Successor.py
        assert price<U and 25/X<sigma and sigma<upper<s
        gain=a*((s-upper)*(s+upper-2*sigma)-2*sigma**2*(-s/sigma).exp())-U
        show('persistence into',5+i,'tangent slope, price, saving lower',c*Gd+GL,price,gain)
        assert gain>aim
def fixed_obs():
    V,w,r0,m=r('.000817 .347 .000035 .0313')
    report=(V/2).exp()*(V*((3*w).exp()-1)/w+m*V/2+r0*f('3.607')*f('4.5').exp())
    assert report<f('.03') and (-f('.5')).exp()<f('.607')
    for t in r('.59 3.32'):
        gap=(t-f('.03'))**2*Q(t-3)-f('.092')-a*t*(f('9.70')-t)
        show('fixed observation',t,report,gap)
        assert gap>0
    assert f('.31')-(f('.04')**2+f('.2')**2).sqrt()>f('.092')
    for t,x in [r('3.13 1'),r('5.70 1.6')]:
        k=(t-f('.24'))/(1+(-f('8.659')-x*t+t*t/2).exp())
        assert x*k>1 and k*k*Q(x)>f('.8939')
        show('fourth exclusion',t,k*k*Q(x))
def attach():
    P,Y,D,h,l,r1=r('.156 .092 9.44 .59 1.09 1.52')
    def disc(q,K,c):
        b=q-f('.115')/16
        z=f('.6825')-f('2.1')*P-f('.7')*q+c
        assert b>0 and z>0 and 4*b*z>K*K
        return 4*b*z-K*K
    assert a*D+(Y-f('.27'))/D<f('.35875')
    gap1=disc(f('.114'),f('.35875'),a)
    gain=f('.526')*h*h/2+f('.014')*(f('1.75')*h*h-h**4/8)
    lower=f('.310')+h*(f('3.5')-h*h/2)*f('.014')
    upper=a*(D-h)+(Y-P-f('.099'))/D
    assert gain>f('.099') and lower>f('.3374') and upper<f('.3368')
    z=arb(2).sqrt()*(r1-l)
    def B(y):return P+a*y*(D-y)+(Y-P)*y/D
    top=(a*(D-2*r1)+(Y-P)/D)*z.cos()+arb(2).sqrt()*(B(r1)-f('.31'))*z.sin()
    low=f('.460')+l*(f('3.5')-l*l/2)*f('.014')
    assert B(l)>f('.35') and a*(D-l)+Y/(D-r1)<f('.35')
    assert low>f('.504') and top<f('.48')
    show('common attachment, short discriminant slack, middle and long gaps',gap1,lower-upper,low-top)
    for i,line in enumerate(['8.79 5.70 .079 3.39 4.57 4.57','9.44 7.87 .092 3.59 5.10 4.75']):
        d,g,p,c,C,m=r(line)
        assert d-g<f('3.16') and (d-g)*(d-f('8.80'))<f('1.40')
        H=f('.67314') if i else f('.007')+a*f('3.946')**2
        assert P+a*c*c<H and f('.038')*m*m>p+a*(d-C)**2
        show('distances',5+i,H-P-a*c*c,f('.038')*m*m-p-a*(d-C)**2)
    assert f('1.8')**2*Q(f('.9'))>f('.34')
    assert f('3.60')**2*Q(f('1.80'))>f('.34') and f('1.80')*arb(3).sqrt()<arb.pi()
    for K0,C,H,r0,W in [r('7.84 .217 .37 1.195 8.79'),r('8.56 .19 .56 1.11 9.439')]:
        assert K0-C*H+r0>W
    assert (f('.31')-f('.17'))*(2-2*f('.56')**2/3)>f('.25')
    # Fifth attachment refines to a .223 risk ceiling below t=7.31.
    gap=disc(f('.067'),f('.26912'),f(0))
    t,R,b,B,w=r('5.70 7.31 .20 8.71 .24')
    H=lambda t,c: t/2+(c-B)/t
    assert f('8.71664')-f('.0009')/2>B
    assert H(t,(b/(1-b)).log())>f('1.07') and f('1.07')*b*(t-w)>1
    assert 1-b-(1-b).log()<f('1.024')
    assert (t-w)*H(t,f('1.024'))/2>2
    risk=(R-w)**2*(Q(H(R,f('1.024')))-Q(f(5)))
    show('fifth refined short-contact test, discriminant slack and opposing lower',gap,risk)
    assert risk>f('.230')
def length():
    # Uniform two-tangent exclusion for 3.75 <= h_star <= 4.15.
    e,d,l=r('.207 .24 3.16')
    q0=e+d
    b=f('.44')
    assert f('.78')*b*(l-e)>1 and 1-b-(1-b).log()<f('1.14')
    assert f('.78')+(f('1.14')-(b/(1-b)).log())/l<f('1.22')
    assert (l-e)**2*Q(l)<f('.008') and f('8.80')**2*Q(f('5.4'))<f('.00001')
    assert (l-e)**2*Q(f('1.22'))-f('.008')>f('.96')>f('.156')+a*f('4.15')**2
    for i,(x,K,k,tau) in enumerate([r('2.37 .06590 .02406 .008'),r('2.78 .0259856 .0083697 .00001')]):
        phi=(-x*x/2).exp()/(2*arb.pi()).sqrt()
        assert k>phi and K<Q(x)+x*phi and k*f('1.95')<A
        for v,D0 in ([r('.64 7.50')] if i==0 else [r('.64 7.50'),r('.76 8.28')]):
            m=f('3.39')/v
            assert f('9.12')-m*D0<0
            assert K-k*(3*D0/2-2*q0)+k*m<0 and 2*f('.40')>v
        for j in (0,1):
            h,B,z,t1,c0,m0=(r('3.75 10.26 7.26 8.04 3.39 35.06') if j==0
                            else r('4.15 13.65 7.90 8.80 3.59 43.76'))
            def odds(s):return q(m0-c0)/q(m0+s)-1
            assert odds(h).log()>(f('10.2602') if j==0 else f('13.8066'))>B and odds(f('2.20')).log()>7
            assert ((m0+h)/25+1/(m0+h))/(1-(-f(7)).exp())<f('1.95')
            assert f('.047')*c0<d and f('.047')*f('4.40')<e
            assert 1/odds(h)<(f('.000035') if j==0 else f('.0000014'))
            def U(t):return f('.156')+a*t*(2*h-t)
            def margin(t):
                H=(t+d)/2-(B-f('1.14'))/(t+d)
                return (t-e)**2*(K-k*H)-tau-U(t)
            assert U(t1)<0
            low,up=(l,z) if i==0 else (z,t1)
            show('length',j+5,'tangent',x,'odds log and endpoint gaps',odds(h).log(),margin(low),margin(up))
            cert=[['.068 .0116','.176 .0027'],['.0119 .0516','.00071 .00056']]
            c1,c2=r(cert[i][j])
            assert margin(low)>c1 and margin(up)>c2
persistence()
if environ.get('SIGNALING_EXTENDED')=='1':
    length()
    fixed_obs()
    attach()
print('PASS conditional scalar implications')
