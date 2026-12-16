"""One two-chord and Gaussian pair estimate on all three families.
Run through the shared supervisor, with the editor root as optional argument.
"""
from Rows import root, checked, margins, scales
from flint import arb as A, arb_poly, fmpq as Q, fmpq_poly as Poly, ctx
from types import SimpleNamespace
import json, sys, flint

for name in ('price/strict/matrix67.py','price/I67/model67.py'):
    checked('verification/'+name)
sys.path[:0]=[str(root/'verification'/t) for t in ('price/strict','price/I67')]
import matrix67 as I
from model67 import model,rat,full
from matrix67 import maxval,span,sup,add,mult,lo,hi,g,mass,a0
zero=A(0)
one=A(1)
def chebyshev(x,n):
    p=[Poly([1]),x]
    for _ in range(2,n):
        p.append(2*x*p[-1]-p[-2])
    return p
def families():
    # The eight-cut trial has Chebyshev coefficients in source and phase.
    data=json.loads(checked('verification/entry/price70/basis.json'))['coarse']
    assert len(data)==21 and all(len(row)==92 for row in data)
    pol=chebyshev(Poly([0,Q(5,19)]),21)
    w=[sum((z*p for z,p in zip(row,pol,strict=True)),Poly([]))/10**14 for row in zip(*data)]
    X9=w[:10]
    C9=[w[10+9*i:19+9*i] for i in range(9)]
    X,C=model()
    # Verify eleven-group coefficients and all twelve moving endpoints.
    data=json.loads(checked('proof/Ordinary-lower/match/trial.json'))
    assert len(data)==6
    for j,x in enumerate(data):
        assert X[7+j]==Poly([rat(x['r']),rat(x['speed'])])
        v=x['v']+['0']*(19-len(x['v']))
        assert C[6+j]==[Poly([rat(a),rat(b)]) for a,b in zip(x['c'],v,strict=True)]
    inputs={9:(X9,C9),11:(X[1:-1],C[1:-1]),13:(X,C)}
    flip=Poly([0,-1])
    I.shapes[9]=[arb_poly(x) for x in chebyshev(Poly([0,1]),9)]
    I.shapes[11]=I.shapes[13]
    for n,(X,C) in inputs.items():
        assert len(X)==n+1 and len(C)==n
        assert all(x==-y(flip) for x,y in zip(X,X[::-1]))
        for u,v in zip(C,C[::-1]):
            assert len(u)==len(I.shapes[n])
            assert all(x==(-1)**(j+1)*y(flip) for j,(x,y) in enumerate(zip(u,v)))
    return inputs

def geometry(n,B,X,C,ratio):
    ctx.prec=640
    X=[arb_poly(q) for q in X]
    offsets=[zero]*n
    if n==13:
        # Centers use the original panel coordinate. Velocities cancel.
        orig=full()[1][3:16]
        offsets=[A(u[0][0]-v[0][0]) for u,v in zip(orig,C,strict=True)]
        assert all((u[0]-v[0]).degree()<=0 for u,v in zip(orig,C,strict=True))
    C=[[arb_poly(p) for p in c] for c in C]
    if n in (9,11):
        # Preserve the original auxiliary geometry from J70 for use elsewhere.
        # Chebyshev requires the k^2 derivative bound.
        assert maxval(C[-1][0]-C[0][0],B)+A('.56')<75
        for l,r,c in zip(X,X[1:],C):
            rem=sum((k*k if n==9 else k*(k+1)//2)*sup(maxval(p,B)) for k,p in enumerate(c[2:],2))
            assert maxval(r-l,B)<A('8.50')
            assert 2*(maxval(c[1],B)-rem)/maxval(r-l,B)>A('.029')
    S=[I.panel(l,r,c,n,B) for l,r,c in zip(X,X[1:],C)]
    assert maxval(S[-1].c-S[0].c,B)+A('.30')<90
    for i,s in enumerate(S):
        deviation=-offsets[i]
        assert abs(span(s.l,s.r)+deviation)<A('.21')
        assert all(s.src.mass>u.src.mass or s.src.mass>v.src.mass for u in S[:i] for v in S[i+1:])
    E=[]
    for i,(l,r) in enumerate(zip(S,S[1:])):
        x=r.src.x
        def odds(z,L,R):return (mass(z-L,z)/mass(z,z+R)).log()
        ell=span(odds(lo(x),lo(l.src.h),hi(r.src.h)),odds(hi(x),hi(l.src.h),lo(r.src.h)))
        gap=maxval(r.c-l.c,B)
        jump=gap+r.l-l.r
        d=gap+r.mu-l.mu
        assert jump>6 and A('6.5')<d<A('8.8') and abs(ell)<A('1.5')*(d-A('.24'))
        w=gap if n==9 else r.c[0]-l.c[0]
        # The ten cuts of the preceding family are unchanged. Two new cuts cost rank but have no alignment weights.
        if n==13 and i not in range(1,11):w=zero
        assert (w.is_zero() if n==13 and i in (0,11) else w>0)
        D=gap+offsets[i+1]-offsets[i]
        assert A('6.54')<D<A('8.8')
        assert D*(D/2-A('2.8'))>abs(ell)+ratio.log()
        if n in (9,11):
            assert D<A('8.16')
            assert d<A('7.80' if n==9 else '8.20')
            assert abs(ell)<A('7.70' if n==9 else '9.20')
            assert D*(A('.625')*D-A('3.8')).min(A('1.16'))-abs(ell)-ratio.log()>A('.238' if n==9 else '.210')
        E.append(SimpleNamespace(phase=w*(g(x)/(a0*jump)).sqrt(),jump=jump,d=d,ell=ell))
    ctx.prec=196
    return X,S,E

def cell(n,B,trial,eta,u,v,b):
    eta,u,v,b=map(A,(eta,u,v,b))
    beta=A('.975')
    tau=1+eta
    rho=1-eta
    ratio=tau/rho
    w=A('.0002')
    k=A('.03975')
    K=tau*(1+u+v+w+b)
    C=K/k
    L=K*a0**2*5/(3*(k+A('.60')))
    H=a0*A('.027')/tau-C*(a0*(-rho.log()-eta)/eta)**2/u
    W=1/rho+K*5*A('.055')/(2*(k+A('.60'))*rho**2)
    assert L>H
    assert C/(4*b)<(302 if n==9 else 345)
    p0=A('.008')
    gain=2*(tau*tau.log()-eta)/eta**2-beta-p0
    X,S,E=geometry(n,B,*trial,ratio)
    Y=[[beta if i==j else zero for j in range(n-1)] for i in range(n-1)]
    def square(v,c):
        for i,x in v.items():
            for j,y in v.items():
                if i<=j:Y[i][j]-=c*x*y
    rows=[]
    h=[]
    bounds=[[zero]*3 for _ in S]
    for i,s in enumerate(S):
        l,r,dl,dr=s.src.endpoints
        x=({i-1:(l/(a0*E[i-1].jump)).sqrt()} if i else {})
        y=({i:(r/(a0*E[i].jump)).sqrt()} if i<n-1 else {})
        h.append(add(y,mult(-one,x)))
        mean=add(mult(dl,x),mult(dr,y))
        rows.append(mult(a0,mean))
        square(h[i],W*A('1e-6')+C*A('1e-12')/w)
        square(mean,-L)
        gram=I.mesh(X[i],X[i+1],B)
        for a,row in enumerate((x,y)):
            for z,col in enumerate((x,y)):
                for j,lx in row.items():
                    for k,ly in col.items():
                        if j<=k:Y[j][k]-=(L-H)*lx*ly*gram[a+z]
    for i,e in enumerate(E):
        I.measure(e,S[i],S[i+1],span(one/tau,one/rho))
        for j in (0,1):
            s=i+j
            vj=add(mult(((1-j)*e.ell/2).exp(),h[i+1]),mult(-(-j*e.ell/2).exp(),h[i]))
            rows[s]=add(rows[s],mult(-e.phi[j]*e.m[j].mid(),vj))
            square(vj,2*C*(e.m[j].rad()*e.phi[j])**2/v+W*e.phi[j]*e.z/2)
            bounds[s]=[z+r*ratio for z,r in zip(bounds[s],e.L[j],strict=True)]
    for row in rows:square(row,C)
    centered=max(I.center(s,z) for s,z in zip(S,bounds,strict=True))
    return margins(Y,[e.phase for e in E]),centered,gain
def run():
    print('Python',sys.version.split()[0],'python-flint',flint.__version__,flush=True)
    I.analytic()
    ctx.prec=640
    D=families()
    for n,N,end in [(13,1,'.000247'),(11,12,'.060'),(9,120,'3.38')]:
        opts=('.014','.007','.010','.022') if n==9 else ('.032','.016','.022','.020')
        vals=[]
        for j in range(N):
            B=span(j,j+1)*A(end)/N
            vals.append(cell(n,B,D[n],*opts))
        rows=list(map(min,zip(*(r[0] for r in vals),strict=True)))
        centered=max(r[1] for r in vals)
        gain=min(r[2].lower() for r in vals)
        if n in (9,11): print('PASS original auxiliary J70 slope, lengths, diameter, gaps, log ratios and odds slack')
        print(n,N,opts,'scaling',*scales[n],flush=True)
        print('row lower bounds in millionths',*[int((d*10**6).lower().floor().unique_fmpz()) for d in rows],flush=True)
        print('maximum centered',centered.str(11),'rank before row bonus',gain.str(11),flush=True)
        m=A(0)
        assert centered<A('.055') and min(rows)>m
        rank=gain+9*m/16
        assert rank>A('.006')
        print('retained rank coefficient before row bonus',rank.str(11),flush=True)
    print('PASS all three trial families with the I67 two-chord bound and pair enclosures')
if __name__=='__main__':run()
