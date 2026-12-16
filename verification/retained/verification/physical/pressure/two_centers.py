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

def m(x):return 25*g(x)/q(x)-x
def EX(T,h=0,i=1):
    x=T+h
    return q(x)/q(T)*(m(x) if i==1 else 25-x*m(x))
def odds(l,T):return (q(l)/q(T)-1).log()

def one(ix,i,n,trace=True):
    if ix==0:
        l1,l2,o1,o2,x1,x2,p,W,tmin,D1,D2,j,V,M3,M4,wp,wm,Fmax=row('31.966 31.979 35.894 35.906023 4.19997 4.85 .155 9.439 7.86 11.85 13.7 7.80 .000981 .000094 .000009 .34 .0313 6.50')
        d0,s0,eta0,dz,sz,etaz=row('8.73 8.60 .61 .42 .375 -.132')
    else:
        l1,l2,o1,o2,x1,x2,p,W,tmin,D1,D2,j,V,M3,M4,wp,wm,Fmax=row('40.37161 40.37172 44.60852 44.608791 4.774999 5 .1475 10.05 8.66 16.30 17.30 8.35 .000582 .000046 .0000041 .30 .025 7.10')
        d0,s0,eta0,dz,sz,etaz=row('9.434 9.342 .72 .43 .385 -.133')
    x=x1+(x2-x1)*i/n;X=x1+(x2-x1)*(i+1)/n
    T=o1+x;U=o2+X
    L=odds(l2,T);H=odds(l1,U)
    delta=(x+X-x1-x2)/2;mid=(H+L)/2
    d=d0+dz*delta;s=s0+sz*delta;eta=eta0+etaz*delta
    c=a('.19');low=a('.46')
    h=(H-L)/2
    assert L>D1 and H-eta.log()<D2 and tmin-2*c*h>a('7.69')
    f,D,B=binary(d,mid)
    dmax=d+c*h;dmin=d-c*h
    assert dmax/2+H/dmax+4/dmin<Fmax and dmin*dmin>2*H and (dmin/2)>wp
    assert 0<eta<1 and 0<h
    # Upper and remaining cost
    delta=V*Fmax**2/2+M3*Fmax**3/6+M4*((Fmax*wp).exp()-1-Fmax*wp-(Fmax*wp)**2/2-(Fmax*wp)**3/6)/wp**4
    beta=a('.5')-(L-pi*(pi*H/dmin**2).tan())/dmax**2
    D0=dmin+j;C=1/q(U)
    XX=D0/2-C.log()/D0
    assert XX>3 and XX<D0-3
    rem=D0*D0*C*Q(D0-XX)+((D0-2*XX)**2+4)*Q(XX)+4*(D0-XX)*phi(XX)
    cost=(1+beta*delta)*f*(abs(D*c+B)*h).exp()+(dmax+wm)**2*Q(dmin-wp)+rem
    # Quadratic lower with joint log concavity
    f1,d1,_=binary(s,mid-eta.log())
    r=-2/d1
    prices=[]
    t0=tmin-2*c*h
    chi=a('.25')+1/t0**2+3*(D2**2+pi**2)/t0**4
    gamma=1/(r*r+2*r*(s+c*h-t0)/3)-chi/2
    assert gamma>0 and r>0 and s-c*h>tmin
    for v in [-h,h]:
        fx,dx,_=binary(s+c*v,mid+v-eta.log())
        prices.append(fx*(-(dx+2/r)**2/(4*gamma)).exp())
    g=prices[0].min(prices[1])
    alpha=1/(25+r*r/(eta*g))
    b=1/(25+1/low)
    A,ad,ab=binary(W,mid)
    wmax=binary(W,H)[0]
    slope=(W/4-1/W)*wmax
    assert wmax<a('.052') and 0<alpha<b
    assert a('.5')-H/W**2>1/W
    assert (a('.25')+1/W**2+3*(H**2+pi*pi)/W**4)<(W/4-1/W-(H**2+pi*pi)/W**3)**2 and W/4-1/W-(H**2+pi*pi)/W**3>0
    mu0=EX(U);mu1=EX(T);m2=EX(T,0,2)
    table=[]
    for z in (x,X):
        for v in (-h,h):
            k=s+r+c*v
            t=d+c*v
            A0=A*(1+ab*v)
            y=a('1.50')
            pol=(1-eta)*p+alpha*(k-z-y)**2-A0-b*(W-z-y)**2
            gam=2*(b*(W-z-y)-alpha*(k-z-y))
            const=(1-eta)*p+alpha*(k-z)**2-a('.04')*(t-z)**2-cost
            lin=a('.08')*(t-z)-2*alpha*(k-z)
            loss=(a('.04')-alpha)*m2
            assert lin>0 or lin<0
            val=const+lin*(mu0 if lin>0 else mu1)-loss
            assert gam>0 and k>z and W-z-slope/(2*b)>0
            hinge=y-pol/gam
            assert hinge>0 or hinge<0
            debit=gam*EX(T,hinge) if hinge>0 else gam*(mu1-hinge)
            debit+=alpha*EX(T,k-z,2)+b*EX(T,W-z-slope/(2*b),2)
            table.append(val-debit)
    assert lin.is_finite() and all(k.is_finite() for k in table)
    if trace:show('cell',ix,i,n,L,H,eta,cost,delta,beta,*table)
    assert len(table)==4
    assert all(v>(a('.00111') if ix==0 else a('.00048')) for v in table)
    return min(v.lower() for v in table)

def tests():
    assert a('.31')*(2*a('.53')**2-a(2)/3*a('.53')**4)>a('.155')
    assert (a('.31')-a('.052'))*(2-a(2)/3*a('.53')**2)>a('.46')
    # Stronger coefficient to pay 4/(1-.34)
    assert ((4-a('.34')/2)**2-1)/2>a('6.50')
    assert ((4**2)*(1- (4*a('.032')+a('.032')**2/2)/3)-1)/2>a('6.50')
    assert a('6.50')*(1-a('.34'))>4
    assert ((4*a('.34')).exp()-1)/a('.34')*(a('.000981')/2).exp()<9
    for t,D1,D2 in (row('7.86 11.85 13.70'),row('8.66 16.30 17.30')):
        assert t*t>2*D2 and t/2>D1/t
        r=2*Q(t-4)/Q(t/2-D1/t)
        gain=a('.5')-D2/t**2-2/t
        val=(1-r)*6*gain-r*(a('.5')+18/t)
        show('centered',t,r,gain,val)
        assert r<1 and gain>0 and val>0
    for i,n in [(0,4),(1,8)]:
        ans=min(one(i,j,n) for j in range(n))
        show('least',i,n,ans)
        assert ans>(a('.00111') if i==0 else a('.00048'))
tests()
print('PASS. Four and eight slabs. One constant displacement per physical suffix.')
