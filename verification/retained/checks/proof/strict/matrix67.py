"""Two chords per group and an integer principal-minor certificate.
Run under the shared supervisor. The only external mathematical data are
the two explicitly hashed Gaussian trial polynomials.
"""
from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace as Rec
import os
from flint import arb as A, arb_poly as Poly, ctx
if not __debug__ or 'WITS_SHARED_SLOT_FD' not in os.environ:
    raise RuntimeError('Use shared supervisor, assertions enabled')
ctx.prec=640
a=A
I=A(1); Z=A(0); a0=I/25
lo=lambda x:x.lower()
hi=lambda x:x.upper()
sup=lambda x:hi(abs(x))
span=lambda x,y:A(x).union(A(y))
text=lambda x:x.str(12)
def err(x):return A(0,sup(x))
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def g(x):return phi(x/5)/5
def Q(x):return (x/A(2).sqrt()).erfc()/2
def mass(x,y):return Q(x/5)-Q(y/5)
def maxval(p,B):return p(B.mid())+err(sup(p.derivative()(B))*B.rad())
from model67 import model,legendre
X,C=model()
def trial(n):
    return [Poly(p) for p in X],[[Poly(p) for p in row] for row in C]
shapes={13:list(map(Poly,legendre()))}
def band(j):
    if j==0:return -a('44.76')
    if j==1:return -a('36.05')
    if j==11:return a('36.05')
    if j==12:return a('44.76')
    return a(C[j][0][0])
def hull(y):
    vals=list(y)
    return span(min(lo(v) for v in vals),max(hi(v) for v in vals))
def source(x,h):
    def corner(l,d):
        f=g(l)/mass(l,l+d); t=g(l+d)/mass(l,l+d)
        u=25*(f-t)-l
        return (f,t,u,d-u)
    ends=[hull(v) for v in zip(*(corner(u,w) for u in [lo(x),hi(x)] for w in [lo(h),hi(h)]))]
    mid=(-hi(h)/2).min(hi(x)).max(lo(x))
    M=hull([mass(u,u+lo(h)) for u in [lo(x),hi(x)]]+[mass(mid,mid+hi(h))])
    assert M>0
    return Rec(x=x,h=h,mass=M,endpoints=ends)
def panel(l,r,c,n,B):
    h=(r-l)*(I/2);y=(l+r)*(I/2)
    F=h*y*(I/25); G=h*h*(I/50)
    osc=(2*sup(F.derivative()(B))+sup(G.derivative()(B)))*B.rad()
    z=B.mid()
    # Independent differential recurrence for midpoint moments of affine coordinate
    t=h(z); x=l(z); w=r(z)
    L=t*g(x)/mass(x,w);R=t*g(w)/mass(x,w)
    M=[I]
    for k in range(4*(len(c)-1)):
        M.append(((-1)**k*L-R-F(z)*M[-1]+(k*M[-2] if k else Z))/(2*G(z)))
    assert all(abs(y)<=I for y in M)
    def mean(p):
        assert p.degree()<len(M)
        return sum(v*f for v,f in zip(M,p.coeffs()))
    nonconstant=c[1:]
    f=sum(t(z)*p for t,p in zip(nonconstant,shapes[n][1:]))
    u=mean(f)
    w=f-u
    var=mean(w**2); M3=mean(w**3); M4=mean(w**4)
    assert 0<var<a('.005') and M4>0
    change=sum(sup(p.derivative()(B)) for p in nonconstant)*B.rad()
    du=change+var.sqrt()*(osc/2).sinh()
    delta=du+change
    s=osc.exp()
    sd=var.sqrt()*span(1/s,s).sqrt()+err(change)
    assert sd>0
    v=sd**2
    m3=M3+err((s-1)*(var*M4).sqrt()+3*s*(delta*var+delta**2*var.sqrt())+delta**3)
    m4=span(1/s,s).sqrt().sqrt()*M4.sqrt().sqrt()+err(delta)
    m4=m4.max(Z)**4
    upper=hi(m4)
    m3=m3.intersection(err((hi(v)*upper).sqrt()))
    C=[maxval(v,B) for v in nonconstant]
    l0=sum((-1)**k*v for k,v in enumerate(C,1));r0=sum(C)
    length=2*maxval(h,B)
    rem=sum((k*(k+1)//2)*sup(v) for k,v in enumerate(C[1:],2))
    assert 6<length<a('8.6') and 2*(C[0]-rem)/length>a('.027')
    mu=u+err(du)
    H=sup(span(l0,r0)-mu)
    assert l0<r0 and abs(span(l0,r0))<a('.15') and r0-l0<a('.28')
    assert H<a('.24') and 0<v<a('.005')
    return Rec(src=source(maxval(l,B),length),mu=mu,var=v,m3=m3,m4=m4,h=H,c=c[0],l=l0,r=r0)
def edges(n,B):
    ctx.prec=640
    X,C=trial(n)
    S=[panel(x,y,c,n,B) for x,y,c in zip(X,X[1:],C)]
    assert maxval(S[-1].c-S[0].c,B)+a('.30')<90
    for j,t in enumerate(S):
        assert abs(span(t.l,t.r)+maxval(t.c,B)-band(j))<a('.21')
        assert all(t.src.mass>v.src.mass or t.src.mass>w.src.mass for v in S[:j] for w in S[j+1:])
    E=[]
    for j,(t,w) in enumerate(zip(S,S[1:])):
        x=w.src.x
        d=t.src.h;f=w.src.h
        def odds(c,H,K):return (mass(c-H,c)/mass(c,c+K)).log()
        ell=span(odds(lo(x),lo(d),hi(f)),odds(hi(x),hi(d),lo(f)))
        gap=maxval(w.c-t.c,B)
        jump=gap+w.l-t.r
        distance=gap+w.mu-t.mu
        weight=w.c[0]-t.c[0]
        phase=weight*(g(x)/(a0*jump)).sqrt()
        D=band(j+1)-band(j)
        print('edge',j,*[text(e) for e in (D,distance,ell,t.h)])
        assert weight>0 and phase>0 and jump>6 and a('6.5')<distance<a('8.8') and abs(ell)<a('1.5')*(distance-a('.24'))
        if j not in range(2,10):phase=Z
        assert a('6.54')<D<a('8.8')
        slack=D*(D/2-a('2.8'))-abs(ell)
        E.append(Rec(phase=phase,jump=jump,margin=slack,d=distance,ell=ell))
    ctx.prec=196
    return S,E

def analytic():
    rho=a('.968'); tau=a('1.032')
    assert (a('.27')*a('4.64')).cos()>I/4
    assert a('5.85')+a('.27')+a('.24')<a('6.4')
    ex=(a('.045')+a('.24')*a('5.85')).exp()
    assert ex*16/rho/8**5<70 and ex*256/8**6<70 and ex*4*(I/400).exp()<70 and 8*I/8<a('1.56')
    w=2*70*8**8*(2*A.pi()).sqrt()*(Q(A(9))+I/((2*A.pi()*a('.27')*25).exp()-1))
    assert w<a('1e-6')
    assert 105<a('1.8')**8 and (tau/rho)**2*(I/200).exp()<a('1.15')
    ratio=((a('1.50')-a('6.26'))*a('6.26')).exp()
    assert 1024*ratio<I/1000
    remote=a('1.15')*ratio*1000/999
    m=remote*27*A(3).sqrt()*21**3*(2/rho+tau/rho**2)
    e=remote*4*3**5*19**2
    t=remote*2*19**2*a('12.9')**8
    assert m<a('1e-6') and e<a('1e-6') and t<1
    assert (5+90*A(5).sqrt())/(A(24).sqrt()*a('.84'))<51
    assert a('.24')*a('1.2')<a('.16')*A(5).sqrt()
    print('strip, mean, energy, remote Hermite',*[text(v) for v in [w,m,e,t]],flush=True)
ctx.prec=196
lattice=[(I*k/25,(-(I*k/25)**2/2).exp()) for k in range(226)]
def moments(t,P,sign):
    s=t*t
    H2=s-1;H3=t*(s-3);H4=s*(s-6)+3;H5=t*(s*(s-10)+15);H6=s*(s*(s-15)+45)-15
    v=P.var/2; r=sign*P.m3/6; k=P.m4/24
    x=sup(t)+P.h; X=x*x; f=hi(P.m4)*P.h*(sup(t)*P.h).exp()/120
    e5=f*x*(X*(X+10)+15); e6=f*(X*(X*(X+15)+45)+15)
    e7=f*x*(X*(X*(X+21)+105)+105)
    return ((1+v*H2+r*H3+k*H4+err(e5)).max((-v).exp()),
            t+v*H3+r*H4+k*H5+err(e6), H2+v*H4+r*H5+k*H6+err(e7),
            (H2**2,H3**2,H4**2))
def measure(e,t,w,ratio):
    d=e.d;u=d/2+e.ell/d;v=d/2-e.ell/d
    assert a('1.8')<u<a('5.85') and a('1.8')<v<a('5.85')
    E=Z;M=[Z,Z];L=[[Z,Z,Z],[Z,Z,Z]]
    for j,(h,f) in enumerate(lattice):
        q=(-d*h).exp()
        for s in range(2 if j else 1):
            # Orient the edge toward the side approached by the observation.
            x,y=(u,v) if s==0 else (v,u)
            left,right=(t,w) if s==0 else (w,t)
            A0,A1,A2,U=moments(x+h,left,1-2*s)
            B0,B1,B2,V=moments(y-h,right,2*s-1)
            mix=B0+q*A0
            p=f*(-x*h).exp()/mix
            value=p*(A1*B2+A2*B1)*ratio/(2*mix)
            M[s]+=q*A0*value
            M[1-s]+=B0*value
            E+=p*q*((A1*B0+A0*B1)/mix)**2
            for k in range(3):
                L[s][k]+=p*B0*U[k]
                L[1-s][k]+=p*A0*V[k]
    tol=a('1e-6')
    e.m=[v/25+err(tol) for v in M]
    e.phi=[phi(u),phi(v)]
    e.z=hi(E/25+tol)
    e.L=[[hi((x/25+tol)*e.phi[j]*(d+rad)**2) for x in L[j]] for j,rad in enumerate((w.h,t.h))]
    assert all(x.is_finite() and x>0 for x in [*e.m,*e.L[0],*e.L[1],e.z])
T=2**40
def box(x):
    p=(T*x).lower().floor().unique_fmpz()
    q=(-T*x).lower().floor().unique_fmpz()
    p,q=int(p),-int(q)
    assert p<=q
    return p+q,q-p # center and radius in units 1/(2T)
def certify(A,p):
    # Simple lower by integer Gershgorin, plus .04 pp^t with half price
    n=len(A); M=[[0]*n for i in range(n)]
    q,r=zip(*(box(y) for y in p))
    loss=2*sum(t*t for t in r)
    scale=50*(2*T)**2
    for i in range(n):
        cost=0
        for j in range(n):
            b,d=box(A[min(i,j)][max(i,j)])
            M[i][j]=50*(2*T)*b+q[i]*q[j]
            cost+=d
        M[i][i]-=50*(2*T)*cost+loss
    assert all(M[i][j]==M[j][i] for i in range(n) for j in range(n))
    # Sylvester via exact Bareiss elimination on integer dense matrices.
    previous=1
    pivots=[]
    for k in range(n):
        det=M[k][k]
        assert det>0,('nonpositive minor',k,det,previous)
        pivots.append((10**6*det)//(previous*scale))
        for i in range(k+1,n):
            for j in range(k+1,n):
                r,t=divmod(det*M[i][j]-M[i][k]*M[k][j],previous)
                assert t==0
                M[i][j]=r
        previous=det
    return min(pivots)
def add(x,y):
    return {i:x.get(i,Z)+y.get(i,Z) for i in set(x)|set(y)}
def mult(u,x):return {i:u*t for i,t in x.items()}
def center(t,u):
    h=t.h
    x=(5+2*h*h+u[0]).sqrt()
    y=(19+6*h*h+u[1]).sqrt()
    z=(97+24*h*h+u[2]).sqrt()
    main=(t.var*x*x+abs(t.m3)*x*y+t.m4*y*y/4).sqrt()
    s=main+t.m4.sqrt()*h*(z/6+51*h)
    return hi(s*s*400/399)
def mesh(l,r,B):
    K=2
    h=(r-l)*(I/2)
    y=(r+l)*(I/2)
    F=h*y*(I/25); G=h*h*(I/50)
    osc=(2*sup(F.derivative()(B))+sup(G.derivative()(B)))*B.rad()
    scale=(maxval(h,B)/h(B.mid()))**2 * span((-4*osc).exp(),(4*osc).exp())
    x=l(B.mid()); z=r(B.mid())
    y=[x+(z-x)*k/K for k in range(K+1)]
    d=[25*(g(a)-g(b))/mass(a,b) for a,b in zip(y,y[1:])]
    d=[x]+d+[z]
    U=V=W=Z
    R=mass(x,z)
    for k,t in enumerate(y):
        w=(d[k+1]-d[k])/(g(t)*R)
        b=mass(x,t) if k else Z
        c=mass(t,z) if k<K else Z
        U+=w*c*c
        V+=w*b*c
        W+=w*b*b
    return [scale*v for v in (U,V,W)]
def cell(n,N,j):
    B=span(j,j+1)*a('.000247')/N
    S,E=edges(n,B)
    eta,u,v,w,b,beta,p0,retain,fee=map(a,(
        ('0.032','0.016','0.022','0.0002','0.020','0.975','0.008','0.006','345')))
    rho=1-eta
    tau=1+eta
    L=a('.055')
    alpha=2*(tau*tau.log()-eta)/eta**2
    move=(-rho.log()-eta)/eta
    k=a('.03975')
    P=tau*(1+u+v+w+b)
    C=P/k
    factor=P*a0**2*5/(3*(k+a('.60')))
    H=a0*a('.027')/tau-C*(a0*move)**2/u
    W=1/rho+P*5*L/(2*(k+a('.60'))*rho**2)
    assert C/(4*b)<fee
    assert alpha-beta-p0-a0*a('.08')**2>retain
    rows=[]; h=[]; bounds=[[Z,Z,Z] for i in S]
    phase=[]; d=n-1
    Y=[[beta if i==j else Z for j in range(d)] for i in range(d)]
    def square(v,c):
        for i in v:
            for j in v:
                if i<=j:Y[i][j]-=c*v[i]*v[j]
    for i,t in enumerate(S):
        l,r,left,right=t.src.endpoints
        x=({i-1:(l/(a0*E[i-1].jump)).sqrt()} if i else {})
        y=({i:(r/(a0*E[i].jump)).sqrt()} if i<d else {})
        h.append(add(y,mult(-I,x)))
        mean=add(mult(left,x),mult(right,y))
        rows.append(mult(a0,mean))
        square(h[i],W*a('1e-6')+C*a('1e-12')/w)
        square(mean,-factor)
        cuts=trial(n)[0]
        gram=mesh(cuts[i],cuts[i+1],B)
        assert factor>H
        for a1,row in enumerate((x,y)):
            for b1,col in enumerate((x,y)):
                for k1 in row:
                    for k2 in col:
                        if k1<=k2:
                            Y[k1][k2]-=(factor-H)*row[k1]*col[k2]*gram[a1+b1]
    for i,e in enumerate(E):
        assert e.margin>(tau/rho).log()
        phase.append(e.phase)
        measure(e,S[i],S[i+1],span(I/tau,I/rho))
        for t in range(2):
            s=i+t
            assert e.phi[t]>0 and e.m[t]>0
            # sqrt(m_s) times the difference of consecutive epsilons
            R=add(mult(((1-t)*e.ell/2).exp(),h[i+1]),mult(-(-t*e.ell/2).exp(),h[i]))
            rows[s]=add(rows[s],mult(-e.phi[t]*e.m[t].mid(),R))
            square(R,2*C*(e.m[t].rad()*e.phi[t])**2/v)
            # Average the two exact expressions for the localization energy.
            square(R,W*e.phi[t]*e.z/2)
            bounds[s]=[z+g*tau/rho for z,g in zip(bounds[s],e.L[t])]
    for row in rows:square(row,C)
    all_bounds = [center(t,z) for t,z in zip(S,bounds,strict=True)]
    assert all(item<L for item in all_bounds)
    actual=max(all_bounds)
    assert actual<L,('center',text(actual))
    print('actual',actual);return certify(Y,phase),actual
if __name__=='__main__':
    print('code',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
    analytic()
    print('640/196-bit Arb inputs. Scale',50*(2*T)**2,'penalty 1/25, signed tolerance .08',flush=True)
    assert (5+90*A(5).sqrt())/(A(24).sqrt()*a('.84'))<51
    for n,N in [(13,1)]:
        data=[]
        for j in range(N):
            try:data.append(cell(n,N,j))
            except Exception:
                print('failure',n,N,j,flush=True)
                raise
        print('n, cells, pivot floor in millionths, centered upper',n,N,min(x for x,y in data),text(max(y for x,y in data)),flush=True)
    print('PASS independent approximate-phase determinant certificate')
