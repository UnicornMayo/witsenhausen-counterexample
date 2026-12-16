"""Phase polynomial calculus for the common value comparison. Use python3 -B checks/run.py --uniform from the project root."""
import os,sys
from math import comb,factorial
from pathlib import Path
from types import SimpleNamespace as R
from hashlib import sha256
import flint
from flint import arb as A,arb_poly as P,arb_series as Series,ctx
if not __debug__: raise RuntimeError
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
root=Path(__file__).resolve().parents[2]
sys.argv=[__file__,str(root)]
sys.path.insert(0,str(root/'verification/methods'))
import Common
import matrix67 as I
for f in ('Common','Rows'): Common.checked('verification/methods/'+f+'.py')
ctx.prec=640
inputs=Common.families()
z=A(0); one=A(1); unit=A(0,1)
def sup(x):return abs(x).upper()
def ball(x):return A(0,sup(x))
def val(p):return p(unit)
def mag(p):return sup(val(p))
def chop(p):
    if p.degree()<=N:return p
    return p.truncate(N+1)+ball(val(p.right_shift(N+1)))
def mul(p,q):return chop(p*q)
def sq(p):return mul(p,p)
def mid(p):return P([x.mid() for x in p.coeffs()])
def inv(p):
    q=mid(P(Series(p).inv().coeffs()))
    assert val(p)>0
    return q+ball(val(1-p*q)/val(p))
def rt(p):
    q=mid(P(Series(p).sqrt().coeffs()))
    assert val(p)>0 and val(q)>0,(val(p),val(q))
    return q+ball(val(p-q*q)/(val(p).sqrt()+val(q)))
def log(p):
    assert val(p)>0
    q=mid(P(Series(p).log().coeffs()))
    return q+ball(p[0].log()-q[0])+ball(val(p.derivative()-p*q.derivative())/val(p))
def exp(p):
    q=mid(P(Series(p).exp().coeffs()))
    return q+ball((sup(p[0].exp()-q[0])+mag(p.derivative()*q-q.derivative()))*mag(p.derivative()).exp())
def wid(p):return sum((x.rad() for x in p.coeffs()),z)
def bern(k,i,d):
    return A(sum((-1)**(k-j)*comb(i,j)*comb(d-i,k-j) for j in range(k+1)))/comb(d,k)
def bernmat(d):
    return [[bern(k,i,d) for k in range(N+1)] for i in range(d+1)]
def hull(p):
    assert p.degree()<=N
    return I.hull(sum((u*v for u,v in zip(w,p.coeffs())),z) for w in coeff)
def conv(a,b):
    c=[P([]) for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return [chop(t) for t in c]
def setup(n):
    global N,coeff
    N=8;ctx.cap=N+1;ctx.prec=160
    coeff=bernmat(N)
    B=A({9:'3.38',11:'.06',13:'.000247'}[n])
    eta=A('.032')
    phase=P([B/2,B/2])
    X,C=inputs[n]
    def convert(p):return chop(P(p)(phase))
    X=[convert(x) for x in X]
    C=[[convert(x) for x in row] for row in C]
    return X,C,eta
def panel(n,i,l,r,c):
    h=(r-l)*(one/2); y=(l+r)*(one/2)
    F=mul(h,y)*(one/25);G=sq(h)*(one/50)
    lo=F[0].mid();go=G[0].mid()
    ctx.prec=1540
    # M[k]=integral of u^k exp(-lo u-go u^2) on [-1,1]
    cen=lo/(2*go);w=(2*go).sqrt()
    J=(A.pi()/go).sqrt()/2*(lo*lo/(4*go)).exp()*(((1+cen)*w/A(2).sqrt()).erf()-((cen-1)*w/A(2).sqrt()).erf())
    L=(lo-go).exp();R0=(-lo-go).exp()
    M=[J]
    for k in range(4*(len(c)-1)+2*N+4):
        M.append(((-1)**k*L-R0-lo*M[-1]+(k*M[-2] if k else 0))/(2*go))
    assert go>0 and J>0
    assert all(abs(x)<2*J for x in M)
    ctx.prec=160
    F0=F-lo;G0=G-go
    e=mag(F0)+mag(G0)
    tail=e.exp()*e**(N+1)/factorial(N+1)
    W=[P([1])]
    for j in range(1,2*N+1):
        W.append(chop((-F0*W[-1]-(2*G0*W[-2] if j>1 else 0))*(one/j)))
    def avg(k):
        return sum((p*(M[k+i]/J) for i,p in enumerate(W)),P([]))+ball(tail)
    raw=[avg(k) for k in range(4*(len(c)-1)+1)]
    norm=inv(raw[0])
    a=[sum((v*p[k] for v,p in zip(c[1:],I.shapes[n][1:])),P([])) for k in range(len(c))]
    def expect(a):
        return mul(chop(sum((x*y for x,y in zip(a,raw)),P([]))),norm)
    mu=expect(a)
    a[0]-=mu
    a2=conv(a,a)
    v=expect(a2);m3=expect(conv(a,a2));m4=expect(conv(a2,a2))
    left=sum(((-1)**k*x for k,x in enumerate(c[1:],1)),P([]));right=sum(c[1:],P([]))
    H=max(sup(hull(left-mu)),sup(hull(right-mu)))
    ln=log(h)+log(raw[0])+J.log()-sq(y)*(one/50)-(50*A.pi()).log()/2
    # exact log density ratios for cut charges
    fl=mul(exp(F-G)*(one/J),mul(inv(h),norm))
    fr=mul(exp(-F-G)*(one/J),mul(inv(h),norm))
    # E X = 25(fl-fr), or affine moment, latter tighter
    dm=mul(h,1+mul(raw[1],norm))
    assert 0<hull(right-left)<A('.28')
    assert hull(v)>0 and hull(v)<A('.005') and hull(m4)>0 and H<A('.24')
    assert hull(r-l)>6 and hull(r-l)<A('8.6')
    rem=sum(((k*k if n==9 else k*(k+1)//2)*sup(hull(p)) for k,p in enumerate(c[2:],2)),z)
    assert 2*(hull(c[1])-rem)/hull(r-l)>A('.027')
    if n!=13:
        assert hull(r-l)<A('8.50') and 2*(hull(c[1])-rem)/hull(r-l)>A('.029')
    offset=A(Common.full()[1][3+i][0][0]-inputs[n][1][i][0][0]) if n==13 else z
    assert abs(hull(left)-offset)<A('.21') and abs(hull(right)-offset)<A('.21')
    near= l if hull(l)>0 else r if hull(r)<0 else P([])
    assert hull(A.pi()**2+mul(sq(r-l),sq(near)*(one/2500)-A('.22')))>0
    return R(mu=mu,var=v,m3=m3,m4=m4,H=H,ln=ln,fl=fl,fr=fr,dl=dm,dr=2*h-dm,left=left,right=right,c=c[0],offset=offset)
def geom(n):
    x,c,eta=setup(n)
    panels=[panel(n,i,x[i],x[i+1],c[i]) for i in range(n)]
    edges=[]
    for i,(l,r) in enumerate(zip(panels,panels[1:])):
        gap=r.c-l.c;D=gap+r.offset-l.offset
        jump=gap+r.left-l.right
        d=gap+r.mu-l.mu
        nu=l.ln-r.ln
        u=d*(one/2)+mul(nu,inv(d));v=d-u
        assert hull(jump)>6 and hull(d)>A('6.5') and hull(d)<A('8.8')
        assert hull(D)>A('6.54') and hull(D)<A('8.8')
        for s in [-1,1]:
            assert hull(mul(D,D*(one/2)-A('2.8'))+s*nu)>((1+eta)/(1-eta)).log()
            assert hull((d-A('.24'))*A('1.5')+s*nu)>0
        assert all(hull(t)>A('1.8') and hull(t)<A('5.85') for t in (u,v))
        weight=gap if n==9 else P([0 if (n==13 and i in (0,11)) else inputs[n][1][i+1][0][0]-inputs[n][1][i][0][0]])
        invjump=rt(inv(jump)*25)
        align=mul(mul(weight,invjump),exp(-sq(x[i+1])*(one/100))*(one/(50*A.pi()).sqrt().sqrt()))
        edges.append(R(d=d,u=u,v=v,invjump=invjump,p=align))
    for i in range(n-2):assert hull(2*panels[i+1].ln-panels[i].ln-panels[i+2].ln)>0
    if n!=13:assert hull(panels[-1].c-panels[0].c)+A('.56')<75
    assert hull(panels[-1].c-panels[0].c+panels[-1].right-panels[0].left)<90
    return panels,edges,eta


# W's tangent comparison (Adjacent.py), here evaluated at the global phase bounds.
O=A(1)
def err(x): return A(0,abs(x).upper())
def both(x,y): return A(x).union(A(y))
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
def tilt(s,x,sign):
    # V points toward the opposite group. Its support relative to its mean is at most s.h.
    v=s.var; m=sign*s.m3; b=s.m4
    H=s.h; t=x+err(H); t2=t*t
    R=b.upper()*H*(H*x.upper()).exp()
    x2=x*x
    L=O+v*(x2-1)/2+m*x*(x2-3)/6+b*((x2-3)**2-6)/24+err(R*t*((t2-5)**2-10)/120)
    L=L.max((-v/2).exp())
    w=(v*x+m*(x2-1)/2+b*x*(x2-3)/6+err(R*((t2-3)**2-6)/24))/L
    V=((v+m*x+b*(x2-1)/2+err(R*t*(t2-3)/6))/L-w**2).upper()
    assert V>0 and L>0
    return L,w,V
def laplace(x,p=A(1),k=4):
    # Integral of t^j exp(-xt-pt^2/2) on t>=0.
    z=x/(2*p).sqrt()
    r=[(A.pi()/(2*p)).sqrt()*(z*z).exp()*z.erfc()]
    r.append((1-x*r[0])/p)
    for j in range(2,k+1):
        r.append(((j-1)*r[-2]-x*r[-1])/p)
    return r

def tangentError(d,u,v,left,right,width=A(".28"),precision=A(".96")):
    assert width**2/2<=1-precision and precision>0
    l,f,s=tilt(left,u,1)
    r,g,t=tilt(right,v,-1)
    a=u-f; b=v-g; D=d-f-g
    assert a>0 and b>0 and D>0
    def ip(p,w):return sum(x*y for x,y in zip(p.coeffs(),w))
    # Perturbation around each tangent on both sides of the original crossing.
    # Shifted mean and variance are controlled by the variance in the initial tilt.
    q=P([0,1]); x=P([u.upper()+left.h,1]); y=P([v.upper()+right.h,1])
    dmax=(d+left.h+right.h).upper()
    # Changes in the two own posterior means have the same sign. In particular the
    # gap changes by at most the larger increment, not by their sum.
    J=P([abs(u-v).upper()+left.h+right.h,2])
    B=dmax**2/4-1+J*J*(O/4)
    v0=s.max(t)
    E=v0*q*(dmax**2/2+B)+(s+t)*q*J*(dmax/2)+s*y+t*x
    Wm=v0*q*q*dmax*B
    G=2*dmax*v0*q+dmax**2*v0*q*q
    Jm=[A(0),A(0)]; Jz=A(0); neg=A(0)
    for j,(h,k,p,q0) in enumerate([(l,r,a,b),(r,l,b,a)]):
        slow=h.upper()
        fast=(h*h/k).upper()
        L=laplace(p.lower()-width,precision)
        T=laplace((p+D).lower()-width,precision)
        Jm[1-j]+=slow*ip(E+Wm*(O/2),L)/2
        Jm[j]+=fast*ip(E+Wm,T)/2
        Jz+=fast*ip(G,T)
        # Only outside the positive part of the tangent kernel is signed reweighting needed.
        h0=(q0-O/p).lower()
        assert h0>0
        W=laplace((p+h0).lower(),k=2)
        neg+=slow*D.upper()/2*(-p.lower()*h0-h0*h0/2).exp()*ip(1+(P([p.upper()+h0,1])*P([0,1])),W)

    return Jm,Jz,neg

def half(a,d,K=13):
    # W's positive Euler expansion, Laplace derivatives carried as polynomials.
    ctx.prec=290
    u=[P([]) for _ in range(4)]
    for j in range(K):
        c=A(sum(comb(l,j)*2**(K-1-l) for l in range(j,K)))*(-1)**j/2**K
        x=a+j*d
        b=x[0].mid()
        t=x-b;cap=mag(t);assert b>cap
        Q=laplace(b,k=N+3)
        L=laplace(b-cap,k=N+4)
        for k in range(4):
            h=P([])
            for l in reversed(range(N+1)):h=Q[k+l]/factorial(l)-mul(t,h)
            u[k]+=c*(h+ball(L[k+N+1]*cap**(N+1)/factorial(N+1)))
    out=[h+both(0,g/2**K) for h,g in zip(u,laplace(hull(a).lower(),k=3))]
    ctx.prec=160
    return out
def panelbound(s):
    return R(h=s.H,var=hull(s.var),m3=hull(s.m3),m4=hull(s.m4))
def tlt(s,x,sign):
    v=s.var;m=s.m3*sign;b=s.m4
    h=s.H;w=hull(x)+ball(h);w2=w*w
    rest=hull(b).upper()*h*(h*hull(x).upper()).exp()
    t=sq(x)
    f=1+mul(v,t-1)*(one/2)+chop(x*m*(t-3))*(one/6)+mul(b,sq(t-3)-6)*(one/24)+ball(rest*w*((w2-5)**2-10)/120)
    g=mul(v,x)+mul(m,t-1)*(one/2)+chop(b*x*(t-3))*(one/6)+ball(rest*((w2-3)**2-6)/24)
    return f,mul(g,inv(f))
def isolated(t,D,k,H,K=9,cap=A('.24'),c=A('1.16')):
    # Integrate the exact I67 centered Hermite majorant by Euler expansion.
    assert c>A('.0025').exp()*(1+A('.005')*((A('5.85')*cap).exp()-1-A('5.85')*cap)/cap**2)
    ctx.prec=270
    tot=z
    for sign in (-1,1):
        # u=e^{-d h}; rational factors 1/(1+r*u) or 1-1/(1+r*u)
        d=D.lower()-H if sign<0 else D.upper()+H
        r=c if sign<0 else 1/c
        assert d>0 and d>t and t>0
        x=P([t,sign]);h0=P([1]);h1=x
        for j in range(1,k):h0,h1=h1,x*h1-j*h0
        h2=(h1*h1).coeffs()
        def lap(x):
            return sum((a*b for a,b in zip(h2,laplace(x,k=2*k))),z)
        full=lap(sign*t)
        a=r/(1+r)
        f=z
        for j in range(K):
            coefficient=(-1)**j*sum((comb(l,j)*a**l for l in range(j,K)),z)/(1+r)
            f+=coefficient*lap(sign*t+j*d)
        tot+=full-f if sign<0 else f+full*a**K
    ctx.prec=160
    return I.phi(t)*tot
def pair(e,l,r,eta,width=A('.28'),precision=A('.96'),cap=A('.24'),odds=A('1.16')):
    assert l.H<=cap and r.H<=cap
    u,v=e.u,e.v;d=e.d
    Jm,Jz,neg=tangentError(hull(d),hull(u),hull(v),panelbound(l),panelbound(r),width,precision)
    A0,f=tlt(l,u,1)
    B0,g=tlt(r,v,-1)
    a=u-f;b=v-g;D=d-f-g
    shift=mul(log(A0)-log(B0),inv(D))
    rr=a+shift;ss=b-shift
    height=mul(rt(mul(A0,B0)),exp((mul(b-a,shift)-sq(shift))*(one/2)))
    j0,j1,j2,j3=[mul(height,x+(-1)**k*y) for k,(x,y) in enumerate(zip(half(rr,D),half(ss,D)))]
    product=mul(rr,ss);dif=ss-rr
    M=[chop((mul(rr,product-1)-dif)*j0+(mul(rr,dif)+product+1)*j1+(dif-rr)*j2-j3)*(one/2),
       chop((mul(ss,product-1)+dif)*j0+(mul(ss,dif)-product-1)*j1+(-dif-ss)*j2+j3)*(one/2)]
    Z=chop((product+1)*j0+dif*j1-j2)*(one/2)
    assert hull(rr)>0 and hull(ss)>0 and hull(D)>0 and hull(Z)>0
    assert all(hull(x)>0 for x in M)
    e.sigma=[(wid(x)+eta*(hull(x).upper()+2*neg))/(1-eta**2)+y/(1-eta) for x,y in zip(M,Jm)]
    e.means=[mid(y)*(one/(1-eta**2)) for y in M]
    e.energy=Z+Jz
    e.phi=[exp(-sq(x)*(one/2))*(one/(2*A.pi()).sqrt()) for x in (e.u,e.v)]
    e.L=[[P([isolated(hull(x).lower(),hull(d),k,l.H+r.H,cap=cap,c=odds)*(hull(d).upper()+other.H)**2]) for k in (2,3,4)] for x,other in ((u,r),(v,l))]
def cert(n):
    panels,edges,eta=geom(n)
    a=one/25; k=A('.039');u=eta/2
    c=A('.60');rho=1-eta;tau=1+eta
    B=tau*(1+eta+A('.0002'))
    C=B/k; H=a*A('.027')/tau-C*(a*(-rho.log()-eta)/eta)**2/u
    L=B*a**2*5/(3*(k+c))
    W=1/rho+B*5*A('.065')/(2*(k+c)*rho**2)
    assert L>H and tau/(4*A('.00075'))<345
    assert 2*(tau*tau.log()-eta)/eta**2-A('.975')>A('.014')
    F=W*A('1e-6')+C*A('1e-12')/A('.0002')+25*(L-H)/7
    T=(L+6*H)/7
    D=n-1
    K=[[P([A('.975')]) if i==j else P([]) for j in range(D)] for i in range(D)]
    def add(a,b):return {i:a.get(i,P([]))+b.get(i,P([])) for i in set(a)|set(b)}
    def mult(c,b):return {i:chop(c*v) for i,v in b.items()}
    def charge(b,c):
        for i,x in b.items():
            for j,y in b.items():
                if i<=j:K[i][j]-=chop(c*x*y)
    theta=[];rows=[]
    G=[[P([]) for _ in range(3)] for _ in range(n)]
    for i,s in enumerate(panels):
        x={i-1:mul(rt(s.fl),edges[i-1].invjump)} if i else {}
        y={i:mul(rt(s.fr),edges[i].invjump)} if i<D else {}
        h=add(y,mult(-one,x));theta.append(h)
        m=add(mult(s.dl,x),mult(s.dr,y));rows.append(mult(a,m))
        charge(h,F);charge(m,-T)
    for i,e in enumerate(edges):
        pair(e,panels[i],panels[i+1],eta)
        # Direct square root of phi via exponential, preserving relative accuracy
        ph=[exp(-sq(x)*(one/4))*(one/(2*A.pi()).sqrt().sqrt()) for x in (e.u,e.v)]
        y=add(mult(ph[1],theta[i+1]),mult(-ph[0],theta[i]))
        fee=W*e.energy
        for j in (0,1):
            rows[i+j]=add(rows[i+j],mult(-mul(ph[j],e.means[j]),y))
            fee+=e.phi[j]*(2*C/u*e.sigma[j]**2)
            for h in range(3):G[i+j][h]+=e.L[j][h]*(tau/rho)
        charge(y,fee)
    for b in rows:charge(b,C)
    charge({i:e.p for i,e in enumerate(edges)},-A('.01'))
    eigenbounds=[]
    for s,b in zip(panels,G):
        obj=R(h=s.H,var=hull(s.var),m3=hull(s.m3),m4=hull(s.m4))
        # I67 nonneighbor term is .074. Retain .10 instead of rounding up to 1.
        now=I.center(obj,[hull(g)-A('.90') for g in b])
        eigenbounds.append(now)
    top=max(eigenbounds)
    print('centered upper bounds by panel',*[t.str(6) for t in eigenbounds],flush=True)
    # Test every Bernstein coefficient against one positive matrix.
    from flint import arb_mat
    def coefficient(w):
        def entry(x):
            return sum((u*v for u,v in zip(w,x.coeffs())),z)
        return arb_mat([[entry(K[min(i,j)][max(i,j)]) for j in range(D)] for i in range(D)])
    family=[coefficient(w) for w in coeff]
    center=(family[0]+family[-1])*(one/2)
    M=[[center[i,j].mid() for j in range(D)] for i in range(D)]
    C=arb_mat(M)
    Y=C.inv()
    radius=z
    for B0 in family:
        D0=Y*(B0-C)
        square=D0*D0
        radius=max(radius,sum((square[i,i] for i in range(D)),z).upper())
    assert radius<A('.65')
    margins=[]
    for i in range(D):
        pivot=M[i][i]
        margins.append(pivot.lower())
        assert pivot>0,(n,i,pivot)
        for j in range(i+1,D):
            for k in range(j,D):M[j][k]-=M[i][j]*M[i][k]/pivot
    print('panels',n,'degree',N,'centered',top.str(10),'squared relative radius',radius.str(8),'least pivot',min(margins).str(12),flush=True)
    limits={9:('.06474','.102','.645'),11:('.05462','.096','.00040'),13:('.05443','.029','.000002')}
    assert top<A(limits[n][0]) and min(margins)>A(limits[n][1]) and radius<A(limits[n][2])

def remote():
    # I67 Section 3. No observation lattice or strip checks needed.
    rho=A('.968');tau=A('1.032')
    assert 105<A('1.8')**8 and (tau/rho)**2*(one/200).exp()<A('1.15')
    ratio=(-A('6.26')*(A('6.26')-A('1.5'))).exp()
    assert 1024*ratio<one/1000
    rn=A('1.15')*ratio*1000/999
    assert rn*27*A(3).sqrt()*21**3*(2/rho+tau/rho**2)<A('1e-6')
    assert rn*4*3**5*19**2<A('1e-6')
    assert rn*2*19**2*A('12.9')**8<A('.1')
    assert (5+90*A(5).sqrt())/(A(24).sqrt()*A('.84'))<51
    assert A('.24')*A('1.2')<A('.16')*A(5).sqrt()

if __name__=='__main__':
    print(sha256(Path(__file__).read_bytes()).hexdigest(),flint.__version__)
    remote()
    for n in (9,11,13):cert(n)
    print('PASS full phase ranges, three matrices, no adjacent observation quadrature')
