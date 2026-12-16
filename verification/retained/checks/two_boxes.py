"""Joint enclosure for the two physical chain lengths. Run python3 -B checks/two_boxes.py."""
from pathlib import Path
import os,sys,json,hashlib,fcntl
if not __debug__:raise RuntimeError('Assertions required')
ROOT=Path(__file__).resolve().parents[1]
if "WITS_SHARED_SLOT_FD" not in os.environ:
    lock=(ROOT/'checks/run.py').open('rb')
    fcntl.flock(lock,fcntl.LOCK_EX)
    os.environ["WITS_SHARED_SLOT_FD"]=str(lock.fileno())
sys.path.insert(0,str(ROOT/'verification/methods'))
sys.path.insert(0,str(ROOT/'verification/entry/L63/physical'))
from integral import use_power_bounds
use_power_bounds()
from joincheck import *
from LowDegree import compact as pair
from functools import partial
from flint import __version__ as flint_version
from signed import polys,mag,den,g
from flint import arb_poly as P
from types import SimpleNamespace as NS
assert ROOT==E and ctx.prec==192 and flint_version=='0.9.0'
def closer(x,y):
    s=r('.03')
    delta=r('.088')
    # Outward coordinates on adjoining groups at the signed left cut.
    U=hi((s*(x.g[0]-y.g[1]-2*y.k[0])+delta)/(1-s))
    y.t[0]=cap(y.t[0],iv(lo(y.k[0])-U/2,10))
    x.u[0]=cap(x.u[0],iv(0,(hi(y.d[0])+U)/2),-y.u[0])
    y.u[0]=-x.u[0]
    y.u[1]=cap(y.u[1],iv((lo(y.d[0])-U)/2,10))
    y.d[0]=cap(y.d[0],iv(2*lo(x.u[0])-U,8))
    return U

def coarse(n,B,niter,extra):
    x,y=geo.chain(n,B),geo.chain(4,-B)
    if n==4:x.u[1]=iv('2.68','11.02')
    for j in range(niter+extra):
        if j>=niter:translate(y,x,6)
        x.geom(); y.geom()
        x.population(y);y.population(x)
        x.iterate(y);y.iterate(x)
        if n==3:U=closer(x,y)
        else:
            x.u[0]=cap(x.u[0],-y.u[0]);y.u[0]=-x.u[0]
    if n==3:print('coarse beta upper, first spacing lower upper, excess',*[t.str(7) for t in (hi(x.u[0]),lo(y.d[0]),hi(y.d[0]),U)])
    return [x,y]

def rng(p,b):
    return p(P([b.mid(),1]))(b-b.mid())

def broad(rows):
    return max(map(mag,rows))

def show(*args):
    print(*[x.str(8) if isinstance(x,R) else x for x in args],flush=True)

def basis(n):
    # A single reference on the whole parameter interval.
    F,_=polys()
    # Coefficients in ascending degree and millionths. Only a choice of origin.
    means=[
        [6537133,1014331,2160,-13,-1],
        [13254945,1054884,4009,-37,-2],
        [20309492,1117024,5478,-63,-2],
        [27825384,1196013,6607,-88,-2]]
    t=P([0,1])
    coords=[];obs=[]
    for o,m in [(1,n),(-1,4)]:
        raw=[o*t]
        cuts=[F[k](o*t) for k in range(m)]
        for i in range(1,m+1):
            raw.append(P(means[i-1])(o*t)*r("1e-6"))
        d=[y-x for x,y in zip(raw,raw[1:])]
        k=[q-(x+y)*half for q,x,y in zip(cuts,raw,raw[1:])]
        coords.extend(d+k)
        obs.extend(cuts+raw[1:])
    return coords,obs

def wings(n):
    # Projection from spacings and midpoint corrections to cuts and action means.
    N=2*(n+4)
    eye=Mat([[int(i==j) for i in range(N)] for j in range(N)])
    M=Mat([j for u,m in [(0,n),(2*n,4)]
        for j in ([[int(u<=v<u+i)+(half if v==u+i else Z)+int(v==u+m+i) for v in range(N)] for i in range(m)]
                 +[[int(u<=v<=u+i) for v in range(N)] for i in range(m)])])
    return eye,M

def state(n,B):
    S=coarse(n,B,26,6 if n==3 else 0)
    if n==3:B=cap(B,S[0].u[0])
    S=initial(B,n,S)
    force(S);update(S)
    for arm in S:
        for i in range(arm.n):
            arm.f[i]=cap(arm.f[i],mul(arm.corr[i][0],point_box(arm.d[i],arm.l[i])))
    return NS(B=B,S=S,V=None,z=None,p=None)

def push(A,z,p):
    for side,W,x,y,o in zip(A.S,A.W,scatter(z,A.S),scatter(p,A.S),scatter(A.ob,A.S)):
        m=side.n
        side.d=check_vec(side.d,[a+b for a,b in zip(W[0],x[:m])])
        side.k=check_vec(side.k,[a+b for a,b in zip(W[1],x[m:])])
        side.t=check_vec(side.t,[a+b for a,b in zip(o[:m],y[:m])])
        side.q=side.t
        side.u[1:]=check_vec(side.u[1:],[a+b for a,b in zip(o[m:],y[m:])])
    update(A.S)

def pair_update(S,M):
    for j,A in enumerate(S):
        o=(-1)**j
        labels=[4+o*k for k in range(A.n+1)]
        V=[M[k] if o==1 else flip(M[k]) for k in labels]
        for i in range(A.n):
            v=hi(V[i][1])
            A.v[i]=cap(A.v[i],iv(0,v*v*(v+s*s).exp()))
            cp0=pair(A.d[i],A.l[i],V[i],V[i+1])
            if i+1==A.n:cp0=[a+pm(b) for a,b in zip(cp0,A.fe)]
            A.corr[i]=check_vec(A.corr[i],cp0)

def point(d,l):
    b,R1,R2,R3,R4=pointint(d,l)
    # Two outward enclosures of the same normalized moments, through order four.
    v=precise(d,l,4)
    R1,R2,R3,R4=[cap(z/b,y*d**i) for i,(z,y) in enumerate(zip([R1,R2,R3,R4],v[1:]),1)]
    D=d*d/4-1-R2
    M=d/2-R1;N=d/2+R1
    assert D>0 and M>0 and N>0
    td=(R3-(1+R2)*R1)/d
    tb=(1-R2+R1*R1)/d
    Dd=d/2+(R2*(2+R2)-R4)/d
    Db=(R3-(2+R2)*R1)/d
    # Log pressure derivatives and log price ratio derivatives
    k=d/4-Dd/D-R2/d
    p=half+Db/D-R1/d
    um=M/D
    un=N/D
    K0,p0=stats(d,l)[0][1:]
    k=cap(k,-K0);p=cap(p,p0)
    assert k>0 and p>0
    return k,p,um,un,(half-td)/M-Dd/D,-tb/M-Db/D,(half+td)/N-Dd/D,tb/N-Db/D


def mul(a,b):
    if isinstance(a,Mat):
        return Mat([[mul(a[i,j],b) for j in range(a.ncols())] for i in range(a.nrows())])
    return span([x*y for x in (lo(a),hi(a)) for y in (lo(b),hi(b))])

def point_box(d,l):
    # Used only after checking monotonicity on the enclosing rectangle.
    k,p=stats(d,l)[0][1:]
    assert k<0 and p>0
    return iv(stats(hi(d),lo(l))[0][0].exp(),stats(lo(d),hi(l))[0][0].exp())

def translate(a,b,count):
    # Hold both panel lengths fixed in the translation derivative.
    d,k,u=a.d[0],a.k[0],a.u[0]
    prev,nxt=b.r[0],a.r[1]
    tau=a.mult[0][0]
    U=mul(a.F[1],(-a.l[1]).exp())+pm(r('.00018'))
    t=u+d/2+k
    M=d/2+k+prev
    N=d/2-k+nxt
    ell=geo.ell(t,M,N).union(a.l[0])
    assert M>0 and N>0 and hi(abs(ell))<lo(d)**2*r('.175')
    kap,p=point(d,ell)[:2]
    W=geo.src(-t,M)
    A=source(t-M,M)[2]
    g,w,_,B=source(t,N)
    c=r('.08')
    assert kap>p*((W+g)/25+A-B)/2
    a.F[0]=cap(a.F[0],mul(tau,point_box(d,a.l[0])))
    assert hi(tau)*hi(p)*hi(point_box(d,ell))<c*lo(w)

    def test(y,side):
        small=side==lo
        opp=hi if small else lo
        q=side(k)
        T=u+y/2+q
        L=y/2+q+side(prev)
        R=side(y/2-q+nxt)
        a0=side(tau)
        center=T.mid()
        p0=geo.ell(center,L,R)
        G=a0*stats(y,p0)[0][0].exp()-c*(y/2-q-geo.mean(center,R))-opp(U)
        e=geo.ell(T,L,R)
        z=geo.src(-T,L)+geo.src(T,R)
        D=a0*stats(y,e)[0][2]*point_box(y,e)*z/25-c*variance(T,R)/25
        ret=G+D*(T-center)
        return ret>0 if small else ret<0

    left,right=lo(d),hi(d)
    for side in (lo,hi):
        p,t0=(left,right) if side==lo else (right,left)
        for _ in range(count):
            y=(p+t0)/2
            if test(y,side):p=y
            else:t0=y
        if side==lo:left=p
        else:right=p
    a.d[0]=cap(d,iv(left,right))

def divide(f,j):
    assert f[0,j]>0
    result=mul(f,I/f[0,j])
    result[0,j]=I
    return result

def normalized(X,Y,h,j):
    a=divide(X+mul(Y,lo(h)),j)
    b=divide(X+mul(Y,hi(h)),j)
    return Mat([[a[0,k].union(b[0,k]) for k in range(a.ncols())]])

def source_rows(S,W,numer):
    # Difference between the physical and polynomial endpoints at the same beta.
    # The last N columns multiply the reference values f on the left.
    # Thus they give T in J v = T(-f). Both wings share the middle panel.
    N=2*sum(a.n for a in S)
    e=[row([int(j==i) for j in range(2*N)]) for i in range(2*N)]
    zero=0*e[0]
    offsets=(0,2*S[0].n)
    start=[e[k]*half+e[k+a.n] for k,a in zip(offsets,S)]
    out=[]
    for k,a,other,y,y0,t0 in zip(offsets,S,S[::-1],W,W[::-1],start[::-1]):
        n=a.n
        d=e[k:k+n];m=e[k+n:k+2*n]
        R=[x*half+v for x,v in zip(d,m)]
        B=[x*half-v for x,v in zip(d,m)]
        U=[zero]
        for i in range(n):U.append(U[i]+d[i])
        t=[u+r0 for u,r0 in zip(U,R)]
        L=[R[0]+t0]+[b+w for b,w in zip(B,R[1:]+[zero])]
        g=[];w=[];A=[];D=[];nu=[];theta=[];omega=[]
        dg=[];dw=[]
        loc=[-other.t[0]]+a.t
        ref=[-y0[2][0]]+y[2]
        for x,z,l,h,q,s0 in zip(loc,ref,a.ac,y[3],[-t0]+t,L):
            X=x.union(z);Y=l.union(h)
            u,v,f,b=source(X,Y)
            r2=variance(X,Y)/25
            aa=cap(f*u,1-r2-b*v,iv(0,1))
            bb=cap(b*v,1-r2-f*u,iv(0,1))
            g.append(u);w.append(v);A.append(f);D.append(b)
            nu.append(r2);theta.append(aa);omega.append(bb)
            dg.append(s0*bb-q*r2)
            dw.append(s0*(1-bb)+q*r2)
        backward=zero
        F=[None]*n
        left=[None]*n+[zero]
        right=[None]*n
        net=[None]*n
        c=r('.08')
        for i in reversed(range(n)):
            z=k+i
            dm=t[i]*((w[i]+g[i+1])/25)+L[i]*A[i]-L[i+1]*D[i+1]
            v=nu[i+1];b=omega[i+1];u=theta[i+1]
            nxt=R[i+1] if i+1<n else zero
            dh=c*(U[i]*v+d[i]*(half*(1-b+v))-m[i]*u-nxt*b)+backward
            ds=y[0][i]
            ls=geo.ell(y[2][i],y[3][i],y[3][i+1])
            l=a.l[i]
            qp=a.f[i];qs=numer[k//2+i]
            assert qp>0 and qs>0
            H=iv((lo(qp)*lo(qs)).sqrt(),(hi(qp)+hi(qs))/2)
            ratio=(-l.union(ls)).exp()
            Us=mul(H,ratio)
            backward=mul(dh-mul(dm,H),ratio)
            kap,p,ph,rh,ld,le,rd,re=point(a.d[i].union(ds),l.union(ls))
            F[i]=normalized(dh,d[i]*kap-dm*p-e[N+z],H,z)
            tau,lam,eta=a.corr[i]
            ql=mul(ph,lam/tau)
            qr=mul(rh,eta/tau)
            left[i]=mul(backward+mul(d[i]*ld+dm*le,Us),ql)
            right[i]=mul(dh+mul(d[i]*rd+dm*re,H),qr)
            v=mul(ratio,ql)
            net[i]=mul(dh,v-qr)+mul(d[i]*(mul(ld,v)-mul(rd,qr))+mul(dm,mul(le-1,v)-mul(re,qr)),H)
        ties=[]
        for i in range(n):
            price=net[i]-left[i+1]
            mean_k=a.k[i].union(y[1][i]);mean_d=a.d[i].union(y[0][i])
            gains=dw[i]*(a.cols[i][1]*w[i])-dg[i+1]*(a.cols[i+1][0]*g[i+1])
            ties.append(c*(d[i]*mean_k+m[i]*mean_d-gains)+price+e[N+k+n+i])
        out.append((F,ties,right,left))
    rows0=[]
    for k,(F,ties,right,_),rev in zip(offsets,out,out[::-1]):
        rows0.extend(F)
        for i,g in enumerate(ties):
            prev=right[i-1] if i else rev[3][0]
            rows0.append(divide(g+prev,k+len(F)+i))
    J=stack(rows0)
    assert all(J[i,N+i]<0 if i-k<a.n else J[i,N+i]>0
               for k,a in zip(offsets,S) for i in range(k,k+2*a.n))
    assert all(J[i,N+j]==0 for i in range(N) for j in range(N) if i!=j)
    T=Mat([[J[i,N+j] for j in range(N)] for i in range(N)])
    return grad(J),T

def compare_box(A,eye,M,z,p):
    for a in A.S:
        for i in range(a.n):
            a.f[i]=cap(a.f[i],mul(a.corr[i][0],point_box(a.d[i],a.l[i])))
    W=direct(A.B,[d for w in A.W for x in w[:2] for d in x],A.S)
    _,_,fp=evaluate(A.B,W,A.S)
    J,T=source_rows(A.S,W,fp)
    C=Mat([[J[i,j].mid() for j in range(J.ncols())] for i in range(J.nrows())]).inv()
    def dual(P0):
        return column([span(vals) for vals in zip(*(vector(P0*q+(P0*b)*h) for q,b,h in A.parts))])
    R=dual(C*T)
    H=eye-C*J
    for _ in range(4):z=check_vec(z,vector(R+H*column(z)))
    v=vector(dual(M*C*T)+(M-M*C*J)*column(z))
    p=v if p is None else check_vec(p,v)
    push(A,z,p)
    return z,p

def prepare(A,ref,obs):
    B,S=A.B,A.S
    B0=B.mid()
    e=[rng(x,B) for x in ref]
    W=direct(B,e,S)
    # On each part, enclose -f and its derivative along the reference.
    R0=[]
    count=A.nparts
    for k in range(count):
        L=B0+((2*k+1)-count)*B.rad()/count
        t=pm(B.rad()/count)
        K=L+t
        y=[p(L) for p in ref]
        Y=[rng(p,K) for p in ref]
        slopes=[rng(p.derivative(),K) for p in ref]+[I]
        base,_,_=evaluate(L,direct(L,y,S),S)
        _,fst,_=evaluate(K,direct(K,Y,S),S,dirn=slopes)
        R0.append((-base,-fst,t))
    A.W=W
    A.ob=[rng(x,B) for x in obs]
    A.parts=R0


def balance(X,L,m,D):
    left,right,v,t,f,k=X
    c=r('.08')
    K=D[1]
    y=m[0]
    assert K>0 and hi(L)>0 and left>0 and right>0 and len(D)==7
    report['evaluations']+=1
    H=P([Z,I]+[d/K for d in D[2:]])
    s=c/K
    M=[I,Z,s**2*v,s**3*t,s**4*f]
    R6=iv(0,hi(m[5]))
    # Subtract the leading Y**j before enclosing the higher moments.
    # The sixth coefficient can depend on the action even inside H**j.
    Hpow=[H**j for j in range(5)]
    coeff=[[w[i] for i in range(6)]+[P(w.coeffs()[6:])(y)] for w in Hpow]
    U=[None,Z]+m[1:5]+[R6]
    def correction(j):
        return sum(coeff[j][i]*U[i] for i in range(j+1,7))
    b=cap(correction(1),pm(r('.01')))
    # The measured support bound .364 and m2 < .01 are inputs of the pair test.
    assert m[1]<r('.01') and all(abs(H[j])<half for j in range(2,7))
    for repeat in range(3):
        for j in (4,3,2):
            rhs=sum(comb(j,i)*M[i]*b**(j-i) for i in range(j+1))
            U[j]=cap(U[j],rhs-correction(j))
        U[4]=cap(U[4],iv(lo(U[2]).max(Z)**2,hi(m[3])))
        U[5]=cap(U[5],y*U[4],pm((hi(U[4])*hi(m[5])).sqrt()))
        b=cap(b,correction(1))
    # Here z is the slope measured from both conditional means.
    def trace(o,h):
        A=c+o*K*b/h
        z=cap(iv(0,hi(L)),iv(0,r('.364')/lo(h)))
        for _ in range(3):
            x=cap(y,o*h*z)
            B=P(D[1:])(x)
            assert B>0
            z=cap(z,A/B)
        x=cap(y,o*h*z)
        q=P([a/(i+1) for i,a in enumerate(D[2:],2)])
        gain=A**2/(2*K)-K*(z-A/K)**2/2-z**2*x*q(x)
        return x,cap(25*gain,L)
    a,l=trace(-1,left);b0,g=trace(1,right)
    y=cap(y,iv(lo(a),hi(b0)))
    power=1+P(H.coeffs()[2:])(y)*y
    assert power>0
    six=hi(R6).min(hi(((hi(abs(b))+s*k.root(6))/power)**6))
    return [y]+U[2:5]+[cap(U[5],y*U[4],pm((hi(U[4])*six).sqrt())),six],(l,g)


def store_traces(A,old):
    C=profile(A.S,old)
    if A.S[0].n==3 or old is not None:
        for m,x,L in zip(C.S,C.X,C.L,strict=True):
            m[1]=cap(m[1],iv(lo(L).max(Z)**2*lo(x[2]),hi(m[1])))
    if old is None:
        pair_update(A.S,C.S)
        return C.S
    measure=partial(pair,scaled=True)
    K=[deriv(C,i,measure) for i in range(C.n+1)]
    results=[balance(x,L,m,k) for x,L,m,k in zip(C.X,C.L,C.S,K,strict=True)]
    M=[v[0] for v in results]
    for j,side in enumerate(A.S):
        o=1-2*j
        for k in range(side.n+1):side.cols[k]=check_vec(side.cols[k],results[4+o*k][1][::o])
    pair_update(A.S,M)
    return M

def comparison(A,ref,obs,eye,M,steps):
    z,p=A.z,A.p
    update(A.S);force(A.S);update(A.S)
    prepare(A,ref,obs)
    raw=[x-v for s,W in zip(A.S,A.W) for x,v in zip(s.d+s.k,W[0]+W[1])]
    z=raw if z is None else check_vec(z,raw)
    for _ in range(steps):
        z,p=compare_box(A,eye,M,z,p)
        force(A.S);update(A.S)
    A.z,A.p=z,p

def stages(A,ref,obs,n,counts,parts):
    eye,M=wings(n)
    for count,nparts in zip(counts,parts,strict=True):
        A.nparts=nparts
        A.V=store_traces(A,A.V)
        assert not der.post_launch and len(A.V)==n+5
        assert all(m[1]<r('.01') and m[5]>0 for m in A.V)
        comparison(A,ref,obs,eye,M,count)
        if n==3:
            closer(*A.S)
            A.B=cap(A.B,A.S[0].u[0])
            update(A.S)

def phase_test(rows,h,limit,debit=Z):
    # One estimate for the two ends of a phase bracket.
    # Rows contain a cut error, weight times density, and cut speed.
    assert all(W>0 and V>0 for e,W,V in rows)
    E=debit+sum(e*hi(W) for e,W,V in rows)
    D=sum(lo(W)*lo(V) for e,W,V in rows)
    assert E<r(limit)<r('.96')*h and D>r('.96')
    show('weighted cut error, velocity lower bound, margin',hi(E),lo(D),lo(h*D-E))

def phase(n,A,obs):
    F,C=polys()
    L=r('.006')
    B=A.B
    t=B+pm(L)
    assert r('.05')<t<r('3.38')
    assert n==4 or t>r('1.64')
    rows=[]
    products=[];bounds=[];actions=[];cover=[]
    for o,k,arm,poly,errors in zip((1,-1),(n,4),A.S,scatter(obs,A.S),scatter(A.p,A.S),strict=True):
        z=o*t
        for i in range(k):
            # Reference cuts are the same polynomials F_i(o beta).
            Q=rng(F[i],z)
            der=rng(F[i].derivative(),z)
            gap=rng(C[i+1]-C[i],z)
            e=mag(errors[i])
            rows.append((e,gap*den(Q+pm(e)),der))
            radius=hi(e+L*mag(der))
            bounds.append(radius)
            products.append(hi((mag(Q)+radius)*radius))
        for i in range(k+1):
            u=poly[k+i-1] if i else P([0,o])
            e=errors[k+i-1] if i else Z
            off=rng(u-C[i](P([0,o])),B)+e+pm(L*mag(rng(C[i].derivative(),z)))
            actions.append(mag(off+o*A.V[4+o*i][0]))
        if k==4:
            delta=rng(F[4]-C[4],z)-off
            assert delta>0
            cover.append(lo(arm.alpha-delta))
        else:assert o==1 and arm.alpha>r('3.68')
    # Use the same weight and density on both terms at each cut.
    assert all(W>0 and V>0 for e,W,V in rows)
    margin=sum(lo(W*(L*V-e)) for e,W,V in rows)
    show('weighted phase margin',margin)
    assert margin>r('.0005')
    U,V=max(bounds),max(products)
    show('motion, product, action radius, coverage',U,V,max(actions),min(cover))
    assert max(actions)<r('.21') and min(cover)>r('.25')
    assert U<r('.036') and V<r('.72')
    assert r('6.50')-2*U>6


def bootstrap(n):
    A=state(n,iv('.057','1.65') if n==4 else iv('1.65','3.67'))
    ref,obs=basis(n)
    stages(A,ref,obs,n,[4,2,2],[4,8,12])
    show('spacings, max z, max projection, beta upper',n,broad(A.z),broad(A.p),hi(A.B))
    assert n==4 or hi(A.B)<r('3.35')
    phase(n,A,obs)
    assert (-r('6')*23/25).exp()<1/r(200)
    assert r('.036')*r('.85')*201/199<r('.031')<(1+r('.032')).log()
    assert r('1.644')**2>r('2.7')

def pressure(A):
    d,L=A.d[-1],A.l[-1]
    c=A.corr[-1]
    ratio=stats(d,L)[2][0]*c[2]/c[0]
    raw=precise(d,L,2)
    rho=cap(ratio,(half+raw[1])/d/(R(1)/4-1/(d*d)-raw[2])*c[2]/c[0])
    return A.f[-1],rho,A.cols[-1][1],A.v[-1]

def readouts(A,obs,trial):
    # Fresh central estimates, before the outer cuts have been resolved.
    Q,V=map(r,(trial[4]['r'],trial[4]['speed']))
    B,k,h=map(r,('.057','1.00493','.00025'))
    Z0=r('4.1464')
    BC=iv(Z,B)
    for o,arm,poly,err in zip((1,-1),A.S,scatter(obs,A.S),scatter(A.p,A.S),strict=True):
        m=[A.V[4+i] if o==1 else flip(A.V[4-i]) for i in range(5)]
        E0,z,T=arm.price,arm.alpha,arm.end
        t,u,d=arm.t,arm.u[1:],arm.d
        H,rho,sigma,v=pressure(arm)
        assert r('.2152')<H<r('.2164') and r('.3586')<rho<r('.3605')
        assert r('.03112')<sigma<r('.03212') and v<r('.00042')
        print('signed wing',o,'projected errors',rounded(err))
        print('fourth group',rounded(m[4]),'pressure inputs',rounded([H,rho,sigma,v]))
        assert r('24.10')<t[3]<r('24.25') and r('27.75')<u[3]<r('27.90')
        assert r('3.946')<z<r('4.611') and r('31.66')<T<r('32.52') and E0<r('.079')
        assert d[3]-m[3][0]>r('7.3105')
        assert r('3.653')<d[3]/2-arm.k[3]<r('3.661')
        assert z+25/lo(T)+r('.079')/(r('.08')*lo(z))<r('6.35')
        for val,(a,b) in zip(m[4][:4],[(-30000,240000),(808,850),(40,48),(0,8)]):
            assert a<val*10**6<b
        radius=Z
        for i,x in enumerate(trial[:5]):
            p=poly[i+3] if i else P([0,o])
            delta=rng(p-P([r(x['c'][0]),o*k]),BC)+(err[3+i] if i else Z)
            radius=max(radius,mag(delta+pm(h)+m[i][0]))
            assert r('.060')*mag(r(x['v'][0])-I)<r('.012')
        assert radius<r('.160')
        # Bound the fourth mean relative to the moving trial.
        p=poly[7]
        Y=rng(p-P([Q-Z0,o*k*V]),BC)+err[7]+V*pm(h)
        assert mag(Y)<r('.005')
        show('arm, translated radius and mean error',o,radius,mag(Y))

def bracket(A,obs,trial):
    # Direct ten-cut test before separation. No later fourth-switch bound enters.
    q=[r(t['r']) for t in trial]
    speed=[r(t['speed']) for t in trial]
    c=[r(t['c'][0]) for t in trial]
    k,B,h=r('1.00493'),r('.057'),r('.00025')
    assert k*B+h<r('.0576')
    R0=[200,400,600,2300]
    rows=[]
    for i,u in enumerate(R0):
        e=r(u)/10**6
        for j,o in enumerate((1,-1)):
            l=obs[8*j+i]
            assert mag(rng(l-P([q[i],o*k*speed[i]]),iv(Z,B))+A.p[8*j+i])<e
        assert speed[i]>0 and e+h*speed[i]<r('.0026')
        weight=(c[i+1]-c[i])*den(q[i]+pm(speed[i]*r('.0576')+e))
        rows.append((e,2*weight,speed[i]))
    assert all(arm.end>r('31.66') for arm in A.S)
    assert q[4]+pm(speed[4]*r('.0576'))>r('31.66') and c[5]>c[4]
    debit=2*(c[5]-c[4])*geo.q(r('31.66'))
    assert debit<r('1.957e-9')
    phase_test(rows,h,'.000235',debit)

def fourth_odds():
    # The log ratio grows in both the mean u and the distance D
    # back to the incoming cut. The actual fourth mass excludes the ray.
    zeta,L=r('4.1464'),r('9.0255')
    def odds(u,D):
        return (geo.q(r(u)-r(D))/geo.q(r(u)+zeta)).log()-L
    assert r('-.027')<odds('27.75','3.653')<odds('27.90','3.661')<r('.027')
    assert g(r('32.52'))/geo.q(r('32.52'))<r('1.34')
    assert 1/((L-r('.027')+r('1.34')*(r('3.946')-zeta)).exp()-1)<r('.00017')
    assert r('.027')+r('.00017')<r('.028')
    assert r('8.99')<L-r('.028')<L+r('.028')+r('1.34')*(r('4.15')-zeta)<r('9.07')
    low,high=odds('27.824','3.6555')-r('.00017'),odds('27.828','3.658')
    assert r('-.002')<low<high<r('.002')
    show('conditional fourth log ratio bounds',low,high)

def prices(late):
    # H, rho, sigma, separate error and terminal offset.
    a,c,t,zeta,p=map(r,['.04','.08','.219','4.1464','.0185'])
    sigma=iv('.03112','.03212')
    if late:
        H=iv('.2156','.2160')
        rho=iv('.359','.36002')
        v=r('.00035')
        z=zeta+pm(r('.013'))
    else:
        H=iv('.2152','.2164')
        rho=iv('.3586','.3605')
        v=r('.00042')
        z=iv('3.946','4.611')
    N=r('.000087')
    assert c*r('6.35')*r('.00017')+r('2e-7')<N
    assert z+(H+pm(N))/c>0 and rho>sigma*(z+(H+pm(N))/c)
    assert H*rho+v+r('1e-7')<r('.079')
    # Use monotonicity in all inputs but z. The minimum of this
    # concave quadratic is at an endpoint. Project its vertex onto the segment.
    def low(u):
        return lo(H)*lo(rho)-r('1e-7')-a*hi(sigma)*(u+(lo(H)+N)/c)**2-p+c*t*(u-zeta)
    bottom=min(lo(low(x)) for x in (lo(z),hi(z)))
    zstar=t/lo(sigma)-(hi(H)-N)/c
    arg=zstar.max(lo(z)).min(hi(z))
    top=hi(hi(H)*hi(rho)+v+r('1e-7')-p+c*t*(arg-zeta)-a*lo(sigma)*(arg+(hi(H)-N)/c)**2)
    if late:
        assert r('-.0013')<bottom<top<r('.0013')
        show('conditional price residual',bottom,top)
    else:
        assert r('-.0017')<bottom<top<r('.0017')
        assert r('.00824')<p+iv(bottom,top)-c*t*(z-zeta)<r('.025')
        show('initial price residual',bottom,top)

def conditional(A,ref,obs,trial):
    # Use only after the quadratic budget and the first switch tests.
    q4=r(trial[4]['r'])
    b=r('.000107')
    assert r('.80e-15')<r('7.1268e-8')*b**2
    assert (b+r('.00025'))/r('1.00493')<r('.00042')
    w=b*r(trial[4]['speed'])
    assert w<r('1.238')*b<r('.000133')
    assert r('.018')+r('.000133')<r('.01814')
    A.B=cap(A.B,iv(0,'.00042'))
    A.S[0].u[0]=cap(A.S[0].u[0],A.B)
    for arm in A.S:arm.end=cap(arm.end,q4+pm(r('.01814')))
    comparison(A,ref,obs,*wings(4),1)
    for arm in A.S:
        H,rho,sigma,v=pressure(arm)
        assert r('.2156')<H<r('.2160') and r('.359')<rho<r('.36002')
        assert r('.03112')<sigma<r('.03212') and v<r('.00035')
        u,D=arm.u[-1],arm.d[-1]/2-arm.k[-1]
        assert r('27.824')<u<r('27.828') and r('3.6555')<D<r('3.658')
        assert mag(u+r('4.1464')-q4)+w<r('.0023')
        show('conditional mean and distance to incoming cut',lo(u),hi(u),lo(D),hi(D))
        print('conditional pressure inputs',rounded([H,rho,sigma,v]))
    fourth_odds()
    prices(True)

def central():
    # Use the same nine-panel cut polynomials and quartic means as on [.057,1.65].
    A=state(4,iv(0,'.057'))
    ref,obs=basis(4)
    stages(A,ref,obs,4,[4,2,2,2],[4,4,4,4])
    trial=json.loads((E/'proof/Ordinary-lower/match/trial.json').read_text())
    readouts(A,obs,trial)
    bracket(A,obs,trial)
    prices(False)
    conditional(A,ref,obs,trial)
    print('PASS central inputs before and after the eleven-panel budget')

def main():
    manifest={name:digest for digest,name in (line.split('  ',1) for line in (E/'verification/manifest.sha256').read_text().splitlines())}
    for f in (E/'verification/entry/L63/physical').glob('*.py'):
        assert hashlib.sha256(f.read_bytes()).hexdigest()==manifest[str(f.relative_to(E))]
    for name,digest in manifest.items():assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
    # Profile remainder in Supplement L, using the terminal mass lower bound.
    m=r('8e-9')
    assert geo.q(r('27.66'))-geo.q(r('32.78'))>m
    k=r('.01')-2*m.log()
    assert k<38 and 2*k*r('1.27')+3<100
    assert R(100)*7/720/(1-8*r('.364')**2/49)<r('.998')**2
    extension()
    completion()
    for n in (4,3):
        show('chain positive spacings',n)
        bootstrap(n)
    show('noncentral profile count',report['evaluations'])
    assert report['evaluations']==34
    central()
    assert not der.post_launch and not der.counts['raised']
    assert report['evaluations']==61
    print('PASS direct moment and trace bounds,',report['evaluations'],'updates',flush=True)
    print('PASS signed brackets, action radius .21, weighted mass and central inputs')
if __name__=='__main__':main()
