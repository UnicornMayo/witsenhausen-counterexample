"""Independent Gaussian checks for refitted suffix interventions. Decimal inputs are exact."""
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

import flint
print('H65. Independent prices with python-flint',flint.__version__,ctx.prec,'bits.')

import math
def moment(q0,k):
    xs=[Q(q0)/phi(q0),1-q0*(Q(q0)/phi(q0))]
    for i in range(2,k+1):xs.append((i-1)*xs[i-2]-q0*xs[i-1])
    return xs[:k+1]
def approx(d,B,k=2,n=26):
    d,B=a(d),a(B)
    # q = y - d/2 - B/d. q<0 has parameter d/2-B/d, q>0 d/2+B/d.
    c=d/2-B/d; piv=d-c
    tensor=[[],[]]
    for ix,y in enumerate((c,piv)):
        res=[A(0)]*(k+1)
        for j in range(n):
            coeff=sum(math.comb(i,j)*(1<<(n-i-1)) for i in range(j,n))
            z=A(coeff)*((-1)**j)/(1<<n)
            for r,v in enumerate(moment(y+j*d,k)):res[r]+=v*z
        tensor[ix]=res
    # 1/(1+x) = truncation / (1-((1-x)/2)^n)
    factor=A(1).union(A(1)/(1-A(2)**(-n)))
    out=[(tensor[1][r]*factor+(-1)**r*tensor[0][r]*factor) for r in range(k+1)]
    return d*d*phi(c)*out[0],[t/out[0] for t in out]
def binary(d,B,n=26):
    d,B=a(d),a(B)
    risk,m=approx(d,B,2,n)
    return risk,1/d-d/4+((B/d)**2+2*B/d*m[1]+m[2])/d, a('.5')-(B/d+m[1])/d

D,W,L,delta,c,E,K,a0,low,high=row('8.08 8.79 9.025 .425 .217 .63 9.035 .04 31.66 32.52')

def highprice(delta):
    for u in [-delta,delta]:
        b=L+u-E.log()
        z=K+c*u
        x=a('7.3'); left=a('5.7')+c*(u-delta)
        def upper(t):return 1/t-t/4+(b*b+pi*pi)/t**3+2/(z-t)
        m=2/(z-x)**2-1/x**2-a('.25')-3*(b*b+pi*pi)/x**4
        t=a('7.84')+c*u
        f,fd,fb=binary(t,b)
        sup=a('.993')*E*f/(z-t)**2*(-(fd+2/(z-t))**2/(2*m)).exp()
        assert upper(left)<0 and upper(x)<0 and m>a('.15')
        assert sup>a('.111666') and sup/(1+25*sup)>a('.02945')
        show('high',u,upper(left),upper(x),m,fd+2/(z-t),sup,sup/(1+25*sup))
def rayprob(t):return 25*g(t)/q(t)-t
def ray2(t):return 25-t*rayprob(t)
def hinge(t,r,k):return q(t+r)/q(t)*(rayprob(t+r) if k==1 else ray2(t+r))
def comp(z,u,intercept,tan,slope,new,coef=a('.02945'),contact=a('.47'),detail=True):
    z,u,intercept,tan,slope,new,coef,contact=map(a,(z,u,intercept,tan,slope,new,coef,contact))
    x=K+c*u-z; y=W-z; d=D+c*u-z
    b=1/(25+1/contact)
    h0=(1-E)*a('.17')+coef*x*x-a0*d*d-new-a('1e-6')
    h1=2*(a0*d-coef*x); h2=coef-a0
    r0=(1-E)*a('.17')+coef*x*x-intercept-tan*u-b*y*y
    r1=2*(b*y-coef*x);r2=coef-b
    v=a('1.7')
    lam=r1+2*v*r2
    root=(v*v*r2-r0)/lam
    cut=y-slope/(2*b)
    assert h1>0 and h2<0 and lam>0 and root>0 and cut>0 and x>0 and r2<0
    mind=h0+h1*rayprob(high)+h2*ray2(low)-lam*hinge(low,root,1)-coef*hinge(low,x,2)-b*hinge(low,cut,2)
    if detail:show('comparison',z,u,root,cut,mind)
    return mind

def remote(C,G):
    b=G/2-C.log()/G
    assert b>0 and G-b>2/G
    return C*G**2*Q(G-b)+((G-2*b)**2+4)*Q(b)+4*(G-b)*phi(b)
def price():
    v,w,h=row('.0009 .24 6.5')
    amp=v*((w*h).exp()-1-w*h)/w**2
    r=remote(1/q(high),A(14))
    assert amp<a('.035') and r<a('.000020230')
    show('amp, remote',amp,r)
    for j in row('8.19 8.08'):
        if j> a('8.1'):
            f=binary(j,a('9.392'))[0]
            measured=(j+a('.03'))**2*((1+amp)*f/j**2+a('9.392').exp()*Q(h-w)+Q(j-w))
            u,z=row('.79 4.39')
            av=a0*((2*z-j)*(j-2*u)-2*u*u*(-z/u).exp())
            assert av>a('.155803') and measured+r<a('.140546') and av-measured-r>a('.01525')
            show('first K',av,f,measured+r,av-measured-r)
        else:
            f,fd,fb=binary(j,L)
            upper=f*(delta*abs(fd*c+fb)).exp()
            move,b0=j+c*delta,j-c*delta
            resp=upper*(1+a('.41')*amp)+move*move*(L+delta).exp()*Q(h-w)+(move+a('.03'))**2*Q(b0-w)+r
            b=a('.24')/((L-delta).exp()-1)
            uni=upper*(fb*(1+amp).log()).exp()*(1+b/b0)**2+(move+b)**2*(L+delta).exp()*Q(h-w)+(move+a('.03'))**2*Q(b0-w)+r
            u,z=row('.79 4.39');sz=(z*z+a('.006')/a0).sqrt()
            gain=a0*((sz+z-move)*(move+sz-z-2*u)-2*u*u*(-sz/u).exp())
            assert upper<a('.142747') and resp<a('.144941')
            assert a('.5')-(L-delta-pi*(pi*(L+delta)/b0**2).tan())/move**2<a('.41')
            assert b<a('.00005') and uni<a('.14477') and gain-uni>a('.0202')
            show('second K, unified',f,fd,fb,upper,resp,b,uni,gain,gain-uni)

f0,x0,y0=binary(D,L)
u1=D**2*(a('.5')-y0)
u2=D**3*(x0-1/D+D/4)
def anchor(d,b):
    u=b-L
    m=u2+2*u*u1+u*u
    f=f0*(d/D)*(-(d*d-D*D)/8+u/2+u2/(2*D*D)-m/(2*d*d)).exp()
    return f,1/d-d/4+m/d**3,a('.5')-(u1+u)/d**2,m

print('I. Frozen K76 arithmetic at the two interventions')
def pre():
    assert g(high)/q(high)<a('1.34') and low/25>a('1.26')
    assert 25/low<a('.79')
    assert a('8.99')-a('1.34')*(a('4.15')-a('3.946'))>a('8.66')
    assert a('9.07')+a('1.34')*(a('4.39')-a('4.15'))<a('9.392')
    assert a('.007')-a('.08')*a('.03')*(a('4.611')-a('4.39'))>a('.006')
    assert q(a('24.25'))-q(low)>a('4e-7')
    assert a('.135')*25*q(a('27.72'))/(a('27.72')*a('4e-7'))<a('.00451')
    assert D-c*delta+a('6.90')>14
    for l,r,y in [('3.13','4.8','1'),('4.8','5.15','1.17'),('5.15','5.7','1.6')]:
        l,r,y=map(a,(l,r,y))
        amp=(l-a('.24'))*sigmoid(a('8.659')+r*y-r*r/2)
        show('K76 first prices',l,r,amp*amp*Q(y))
        assert y*amp>1 and y<l and amp*amp*Q(y)>a('.8939')
    assert a('.079')+a0*a('4.39')**2<a('.85')
    v,w,h=row('.0009 .24 7.3')
    assert v*(v/2).exp()*(((w*h).exp()-1)/w+w/2)<a('.018')
    assert (1-a('.018')/a('5.7'))**2*(-v/2).exp()>a('.993')
    assert 100*(L+delta).exp()*Q(h)<a('1e-6')
    assert a('8.66')-v/2>a('8.659')
    assert (a(4)/13)*(1-a('1.12').cos())>a('.17')
    assert (a(4)/13-a('.046'))*(1-a('1.12').cos())>a('.47')*a('.56')**2
    assert a('.31')*(2-a(2)*a('.56')**2/3)*a('.56')**2>a('.17')
    assert (a('.31')-a('.046'))*(2-a(2)*a('.56')**2/3)>a('.47')
pre()
price()
highprice(delta)
fw,df,fb=binary(W,L)
fmax=binary(W,L+delta)[0]
assert fmax<a('.046') and (W/4-1/W)*fmax<a('.096')
assert (a('.5')-(L+delta)/W**2)**2>1/W**2
E2=(L+delta)**2+pi*pi
assert 1/W-W/4+E2/W**3<0
assert W**2/16-a('.75')-(a('.5')+1/W**2)*E2/W**2>0
assert a('.993')*fw-a('.03754')>delta*abs(a('.993')*fw*fb-a('.01485'))
show('low price and slope',fw,fw*fb,fmax)
for z,bds in zip(row('3.91765 4.398'),(row('.00680 .00204'),row('.00993 .00467'))):
    for u,bound in zip([-delta,delta],bds):
        assert comp(z,u,.03754,.01485,.096,.14517)>bound

print('II. Integrated new risk and one evaluation for all late supports')
v,w=row('.0009 .24')
assert D-c*delta>a('7.98') and D+c*delta<a('8.20')
assert a('4.10')+a('13.45')/a('7.98')<6
assert v*((6*w).exp()-1-6*w)/w**2<a('.028')
new=a('.142747')*(1+a('.00005')/a('7.98'))**2*(1+a('.028')/2)+a('8.23')**2*Q(a('7.74'))+a('.000020230')
assert new<a('.14478')
j=D+c*delta
u,z=row('.79 4.39');sz=(z*z+a('.006')/a0).sqrt()
gain=a0*((sz+z-j)*(j+sz-z-2*u)-2*u*u*(-sz/u).exp())
assert gain-a('.14478')>a('.0202')
show('new risk, persistence saving',new,gain-new)
show('one anchor',f0,x0,y0,u1,u2)
r=a('1.195')
for u in [-delta,delta]:
    t=a('7.84')+c*u
    b=L+u-E.log()
    j,der,db,m=anchor(t,b)
    left=a('5.7')+c*(u-delta)
    curv=a('.25')+1/left**2+3*m/left**4
    show('high one anchor',u,j,der+2/r,m,curv)
    assert j>a('.25487') and abs(der+2/r)<a('.021') and curv<a('.53')
    assert left>t-a('2.233')
assert 1/(r*r+2*r/3)-a('.265')>a('.18')
assert 1/(r*r+2*r*a('2.233')/3)-a('.265')>a('.045')
assert a('.021')**2/(4*a('.18'))<a('.00062')
j=a('.993')*E*a('.25487')/(r*r)*(-a('.00062')).exp()
assert 1/(25+1/j)>a('.02944')
val,_,sb,_=anchor(W,L)
amx=anchor(W,L+delta)
show('low one anchor',a('.993')*val,a('.993')*val*sb,amx[0])
assert amx[2]>1/W
assert amx[0]*(W/4-1/W)<a('.094') and amx[0]<a('.046')
assert a('.993')*val-a('.03748')>delta*abs(a('.993')*val*sb-a('.01490'))
assert a('.03748')+a('.01490')*delta<a('.046')
def transfer(intercept,slope,decay,cost,coef,bd,claim):
    b00,b01,b10,b11=bd
    for z,bds in zip(row('3.946 4.39'),((b00,b01),(b10,b11))):
        for u,bound in zip([-delta,delta],bds):
            assert comp(z,u,intercept,slope,decay,cost,coef)>bound
    assert b01<b00 and b11<b10 and b11-b10<b01-b00
    for z in row('3.946 4.15 4.39'):
        th=(z-a('3.946'))/a('.444')
        lm=(a('.47')+(a('1.26') if z<a('4.15') else a('1.34'))*(z-a('4.15')))/a('.85')
        f=(1-th)*((1-lm)*b00+lm*b01)+th*((1-lm)*b10+lm*b11)
        show('coupled lower',z,lm,f)
        assert 0<lm<1 and f>claim
transfer(.03748,.0149,.094,.14478,.02944,row('.00735 .00262 .01018 .00498'),a('.0053'))
assert a('.0053')/a('.37')>a('.014') and a('.0053')/a('.0629')>a('.084')
assert a('3.946')**2-a('.149')/a0>a('3.44')**2

print('III. Early persistence with the same integrated bound')
def early(lo,hi,H,d,C,k,bound):
    lo,hi,H,d,C,k,bound=map(a,(lo,hi,H,d,C,k,bound))
    b=H-a('.25')
    remoteCut=a('4.60')
    z=(1+a('.95').sqrt())*H
    assert z>d and a0*d>a('.002')*H
    def available(m):
        T=m+b; r=H-b; p=q(m+H)/q(T)
        h=rayprob(T)+b
        h2=ray2(T)+b*b+2*b*rayprob(T)
        I=1-p
        J=h-p*(H+rayprob(m+H))
        K0=h2-p*(H*H+2*H*rayprob(m+H)+ray2(m+H))
        return a0*((z-d)*(z+d-2*h)-hinge(T,z-b,2)-z*z*I+2*z*J)-a('.002')*K0
    J0=a('5.70')
    N0=q(hi+b)
    mass=q(hi-C)-q(hi)+((J0*k)**2*a('12.5')-hi*J0*k).exp()*(q(hi-25*J0*k)-q(hi+b-25*J0*k))
    B=(mass/N0).log()
    assert B>0 and d/2+(B+4)/d<J0
    y=d/2+(B+(a('.08')/a('.92')).log())/d
    assert a('.08')*d*y>2 and k*b<a('.59') and y>0
    assert d+4-remoteCut>2/(d+4) and 2*remoteCut+4>d+4 and N0*(4*remoteCut+8).exp()>1
    earlier=(d+4)**2*Q(d+4-remoteCut)/N0+20*Q(remoteCut)+4*(remoteCut+4)*phi(remoteCut)
    left=(2*a('.59')*d+a('.59')**2+a('.08')*d*d)*Q(d-y)
    m1=(B*B+pi*pi)/(2*d*d);m2=(B**4+6*pi*pi*B*B+5*pi**4)/(4*d**4)
    risk=pi*d*phi(d/2)*(B/2).exp()*(1-m1**2/m2*(1-(-m2/m1).exp()))
    saved=available(lo).min(available(hi))-risk-left-earlier
    show('early',lo,hi,B,y,d/2+(B+4)/d,available(lo),available(hi),risk+left+earlier,saved)
    assert saved>bound
early(7.5,10.4,4,7.2,4.19,.100,.00426)
early(10.4,15.2,4.15,7.5,4.36,.135,.01433)
early(15.2,23.3,4.4,8.05,4.36,.135,.01539)

print('PASS. Original interventions, one trial, occupied component and early departures.')
