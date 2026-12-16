"""Independent Gaussian checks for the late continuation. Decimal inputs are exact."""
import os
if not __debug__ or not os.getenv("WITS_SHARED_SLOT_FD"): raise RuntimeError('supervised with assertions only')
from flint import arb as A,ctx
ctx.prec=320
def a(x): return x if isinstance(x,A) else A(str(x))
def row(s): return tuple(map(a,s.split()))
pi=A.pi()
def phi(t):return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t):return (t/A(2).sqrt()).erfc()/2
def q(t):return Q(t/5)
def g(t):return phi(t/5)/5
def show(*arg):print(*[x.str(12) if isinstance(x,A) else x for x in arg])
import flint
print('H72 sixth pair and ray bounds, python-flint',flint.__version__,ctx.prec,'bits')

def moment(q0,k):
    xs=[Q(q0)/phi(q0),1-q0*(Q(q0)/phi(q0))]
    for i in range(2,k+1):xs.append((i-1)*xs[i-2]-q0*xs[i-1])
    return xs[:k+1]

from flint import arb_poly as P
from math import factorial as fact,comb
from functools import lru_cache
def half(x,d,h=0,N=25):
    z=x-a(h)
    y=moment(z,N)
    v=moment(z+d,N)
    # 8/9 <= (1+v)^(-1)/(1-v/2) <= 1 for 0<=v<=1.
    return [uion(A(8)*(b-c/2)/9,b-c/2) for b,c in zip(y,v)]
def price_moments(d,L,h=0):
    u=L/d
    p=half(d/2+u,d,h)
    m=half(d/2-u,d,h)
    norm=p[0]+m[0]
    return [(x+((-1)**i if h==0 else 1)*y) for i,(x,y) in enumerate(zip(p,m))],norm
def folded(dl,du,ll,lu,h):
    m1,b1=price_moments(dl,lu)
    m2,b2=price_moments(du,ll)
    mus=[(x/b1).union(y/b2) for x,y in zip(m1,m2)]
    mus[0]=A(1)
    def positive(v):
        return [x/b1 for x in price_moments(dl,lu,v)[0]]
    return mus,positive(h),positive(2*h)
def mean(pol,m):
    assert len(pol)<=len(m)
    return sum(c*m[i] for i,c in enumerate(pol))
def hp(x,n,sign=-1):
    z=[x*0+1,x]
    for i in range(1,n):
        z.append((x*z[i]+sign*z[i-1])*(A(1)/(i+1)))
    return z
def avgbox(dl,du,ll,lu,h):
    assert dl*dl>2*lu
    return ((dl/2+ll/dl, du/2+lu/du),(dl/2-lu/dl,du/2-ll/du)),folded(dl,du,ll,lu,h)
def bern(x,N):
    lo,hi=x
    @lru_cache(None)
    def mono(n,i):
        assert 0<=n<=N and 0<=i<=N
        return sum(comb(i,k)*comb(N-i,n-k)*hi**k*lo**(n-k) for k in range(n+1))/comb(N,n)
    return mono
def hermco(mono,n,i,sign):
    return sum(((-1)**p)*P([mono(n-2*p-k,i)*sign**k/(fact(k)*fact(n-2*p-k)*fact(p)*2**p)
                                for k in range(n-2*p+1)]) for p in range(n//2+1))
def uion(a,b):return a.union(b) if a is not None else b
def linear(both,m,U,V,nmax,px=8,pw=3):
    # x is tested side, w the other
    final=[]
    for orient,mm,side in ((1,U,0),(-1,V,1)):
        x0=bern(both[side],px);w0=bern(both[1-side],pw)
        terms=[[None,None] for i in range(nmax)]
        lowD=lowJ=None
        for i in range(px+1):
            H=[hermco(x0,n,i,orient) for n in range(nmax+1)]
            # X=x0+orient*t; W=w0-orient*t
            X=H[1];XX=H[2]*2+1
            for j in range(pw+1):
                W=hermco(w0,1,j,-orient)
                WW=hermco(w0,2,j,-orient)*2+1
                den=mean(XX*W+X*WW-X-W,m)
                pri=mean((XX if orient==1 else WW)+X*W,m)
                assert den>0 and pri>0
                lowD=den if lowD is None else lowD.min(den)
                lowJ=pri if lowJ is None else lowJ.min(pri)
                for n in range(2,nmax):
                    # x h_n(x)=(n+1)h_{n+1}+h_{n-1}
                    G=(n+1)*(WW-1)*H[n+1]-n*W*H[n]-H[n-1]
                    T=orient*((n+1)*W*H[n+1]-(n-1)*H[n])
                    terms[n][0]=uion(terms[n][0],mean(G,m)/den)
                    terms[n][1]=uion(terms[n][1],mean(T,m)/pri)
        show('den',orient,lowD.lower(),lowJ.lower())
        for i in range(2,nmax):
            show('coeff',orient,i,*[z for x in terms[i] for z in (x.lower(),x.upper())])
        final.append([sum(mul(mm[i],terms[i][j]) for i in range(2,nmax)) for j in range(2)])
    return [x+y for x,y in zip(*final)]

def mul(a,b):
    x=None
    for y in (a.lower(),a.upper()):
        for z in (b.lower(),b.upper()):x=uion(x,y*z)
    return x
def raw(lo,hi,v,lim,nmax):
    w=abs(lo).max(abs(hi))
    return [None,None,A(0).union(v),a(lim[0]).union(a(lim[1]))]+[
        A(0).union(v)*w**(j-2) if j%2==0 else mul(lo.union(hi),A(0).union(v))*w**(j-3)
        for j in range(4,nmax+1)]
def major(Y,mv,nmax,h,cap):
    y,z=Y
    loose=hp(P([z+h,1]),nmax,1)
    # signed Hermite at intercept, expanded as a polynomial in the signed translation
    mid=hp((y+z)/2,nmax)
    t=(z-y)/2
    mx=[sum(abs(mid[j-i])*t**i/fact(i) for i in range(j+1)) for j in range(nmax)]
    def absH(n):return P([mx[n-i]/fact(i) for i in range(n+1)])
    cut=[abs(mv[nmax]).upper()*(z*cap).exp()*loose[nmax-j] for j in range(3)]
    full=[cut[j]+sum(abs(mv[i]).upper()*absH(i-j) for i in range(2,nmax)) for j in range(3)]
    return cut,full
def maxp(A0,B0):
    return P([abs(A0[i]).max(abs(B0[i])) for i in range(max(len(A0),len(B0)))])
def same(t):return t*(A(10)**6)

def run(dl,du,c,d):
    va,vb,h=row('.000981 .000581 .367')
    dl,du,c,d=map(a,(dl,du,c,d))
    nmax=8
    U=raw(-a('.0313'),a('.34'),va,(-8e-6,.000094),nmax)
    V=raw(-h,a('.0241'),vb,(-.000045,4e-6),nmax)
    for k in range(4,nmax+1):
        U[k]=U[k].intersection(a('-.000009').union(a('.000009'))*a('.34')**(k-4))
        V[k]=V[k].intersection(a('-.0000031').union(a('.0000031'))*h**(k-4))
    assert a('.0313')**3/4<a('8e-6') and a('.0241')**3/4<a('4e-6')
    assert (va/2).exp()<a('1.001') and va/2<a('.0005')
    intervals,(m,me1,me2)=avgbox(dl,du,c,d,h)
    X,W=intervals
    show('intercepts',*X,*W)
    show('moments',m[1],m[2],m[3],m[4],me1[0],me2[0])
    lin=linear(intervals,m,U,V,nmax,max(nmax,6),2)
    F0=dl*(dl**2/4-1-(d*d+pi*pi)/dl**2)
    E0=dl*(X[0]+m[1].lower())
    show('baseline',F0,E0)
    (u,v,w),(a1,b1,c1)=major(X,U,nmax,a('.34'),a('.34'))
    (uu,vv,ww),(a2,b2,c2)=major(W,V,nmax,h,a('.0241'))
    x=P([X[1],1]);y=P([W[1],1])
    ft=x*(y*y-1)*u+du*y*v+y*w+y*(x*x-1)*uu+du*x*vv+x*ww
    et=(x*y+1)*(u+uu)+du*(v+vv)+w+ww
    # x*y-1 and powers use positive intercepts only
    assert W[0]>1 and X[0]>1
    cut=[mean(ft,me1)/F0,mean(et,me1)/E0]
    show('linear',*[same(u) for t in lin for u in (t.lower(),t.upper())])
    show('tail',*[same(t).upper() for t in cut])
    inv=a('1.001')
    mag=maxp(a1,a2)
    dif=mag+a('.0005')
    R1=(y*(x+du)-1)*b1+y*c1
    R2=(x*(y+du)-1)*b2+x*c2
    nf=inv*(du*(x*y-1)*dif*dif*a('.25')+dif*maxp(R1,R2)+2*du*b1*b2+c1*b2+b1*c2)
    S=y*b2+c2
    C=S+(du+x)*b1+c1
    base=inv*S*dif+mag*(C+du*P([0,1])*dif)
    ne=inv*(base+du*X[1]*(a1*a1*a('.25')))
    neplus=inv*(base+du*X[1]*a2*dif)
    nl=[mean(nf,me2)/F0,mean(ne,me2)/E0]
    show('nonlinear',*[same(t).upper() for t in nl])
    out=[same(lin[0]+(cut[0]+nl[0])*A(0,1)),
         same(lin[1]+cut[1]*A(0,1)+(-nl[1]).union(mean(neplus,me2)/E0))]
    show('new upper loss',same(mean(neplus,me2)/E0).upper())
    show('bounds',*[t for x in out for t in (x.lower(),x.upper())])
    return out

def coeff_bound(P,G):
    assert all(x>=0 for x in P)
    return max((c*fact(i)/G**i).upper() for i,c in enumerate(P))
def ray():
    dl,du,L,H,V=row('8.07 9.50 13.20 .367 .001')
    a0=1/dl;t=a0*H;c=a('.5')-L*a0**2
    J=a('.25')-a0**2-(L*L+pi*pi)*a0**4
    G=dl*dl*c-dl*H
    u=H*(du/2+L/du)
    e=(V/2).exp()
    A0=e*(1+V*(u.exp()-1-u)/(H*H))
    def rms(x):return ((x+t)**2+a0**2).sqrt()
    S0=rms(c)+rms(1-c)+t
    W=rms(a('.5'))
    y=P([0,1])
    F=(1+t+y)*((S0/2+y)**2+a0*a0)+(1+2*t)*(((S0+t)/2+y)**2+a0*a0)
    E=e*((1+3*t)*(W+t+y)+y*(W+y))
    f=A0*coeff_bound(F,G)/J;eta=2*A0*coeff_bound(E,G)
    assert G>0 and J>0 and c>0 and f<a('10') and eta<a('5')
    show('original cross',A0,J,G,f,eta)
    v=a('.04')
    z=((H*H+4/(v*(1-v))).sqrt()-H)/2
    remote=a('.0000014')
    change=(remote*e)**(1-v)*pi*v/(pi*v).sin()*(z+H)*phi(A(0))*(-v*(1-v)*z*z/2).exp()
    own=(V*((V+H*H)/2).exp()+change.sqrt())**2

    show('own',own)
    assert f<a('4.34') and eta<a('1.45') and own<a('.0000082')
ray()
wide=run(*row('8.07 9.50 11.70 13.20'))

assert wide[0]>-1465 and wide[0]<9453 and wide[1]>-2259 and wide[1]<7998
assert -1465-20*a('1.4')>-1510 and 9453+20*a('1.4')<9490
assert -2259-4*a('1.4')>-2300 and 7998+4*a('1.4')<8100
# Broad elementary alternative for both ray constants
dl,du,L,H,V=row('8.07 9.50 13.20 .367 .001')
inv=1/dl;t=inv*H;c=a('.5')-L*inv**2
G=dl**2*c-dl*H
assert G>16 and a('.25')-inv**2-(L*L+pi*pi)*inv**4>a('.19')
R=(((1-c+t)**2+inv**2).sqrt()+t)
assert R<a('.90') and t<a('.05')
A0=(V/2).exp()*(1+V*((H*(du/2+L/du)).exp()-1-H*(du/2+L/du))/H**2)
assert A0<a('1.048')
y=P([0,1])
assert coeff_bound(a('1.048')*(a('2.15')+y)*((y+a('.90'))**2+a('.020')),A(16))/a('.19')<20
assert coeff_bound(2*a('1.048')*a('1.001')*(a('1.15')+y)*(y+a('.90')),A(16))<4
h,j,M=row('7.80 8.07 6.5e-11')
remote=30*(h+j+12)**3*(-h*j).exp()/M
tail=a('1.4e-6')*(a('.08')*(a('4.4')+25/a('48.13'))+a('.155')/a('4.15'))
show('remote and movement',remote,tail)
assert remote<a('1e-9') and remote+tail<a('1e-6')
assert q(a('31.979'))-q(a('40.09'))>M
assert q(a('40.76'))-q(a('48.13'))>a('1e-17')
assert (-2*a('1e-17').log()+V).sqrt()<10
assert a('.04')*a('.03854')*a('.61')**2+remote<a('.00061')
print('PASS sixth pair, free continuation and earlier groups.')
