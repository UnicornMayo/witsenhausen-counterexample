"""Positive pivot tests for the three common comparisons.
Install in verification/methods, or pass the project path as the sole argument.
Run via checks/run.py or under the shared supervisor. No price samples are needed.
"""
from pathlib import Path
from flint import arb as A,arb_poly as Poly,ctx
from types import SimpleNamespace as Rec
from hashlib import sha256
from fractions import Fraction as F
import flint
import sys,os
assert __debug__
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'verification/methods'))
import Common as data
import matrix67 as I
for path in ("Common.py","Rows.py"):
    data.checked("verification/methods/"+path)

from matrix67 import span,sup,maxval,mass,g,lo,hi,mult,add,a0
ctx.prec=640
one=A(1)
zero=A(0)
trials=data.families()
def domain(n,N,j):
    return span(j,j+1)*A({9:'3.38',11:'.060',13:'.000247'}[n])/N

def geometry(n,B,X,C,ratio):
    ctx.prec=640
    X=[Poly(q) for q in X]
    offsets=[zero]*n
    if n==13:
        # Centers use the original panel coordinate. Velocities cancel.
        orig=data.full()[1][3:16]
        offsets=[A(u[0][0]-v[0][0]) for u,v in zip(orig,C,strict=True)]
        assert all((u[0]-v[0]).degree()<=0 for u,v in zip(orig,C,strict=True))
    C=[[Poly(p) for p in c] for c in C]
    if n in (9,11):
        # Use k^2 for Chebyshev and k(k+1)/2 for Legendre.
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
        assert D*(D/2-A('2.8'))>abs(ell)+ratio.log(),(n,i,D,ell)
        E.append(Rec(phase=w*(g(x)/(a0*jump)).sqrt(),jump=jump,d=d,ell=ell))
    ctx.prec=196
    return X,S,E

def cell(n,B):
    Lambda=A('.065')
    eta=A('.014' if n==9 else '.032')
    u=v=eta/2
    b=A('.020')
    beta=A('.975')
    tau=1+eta
    rho=1-eta
    ratio=tau/rho
    w=A('.0002')
    k=A('.03975')
    B0=tau*(1+u+v+w+b)
    C0=B0/k
    L=B0*a0**2*5/(3*(k+A('.60')))
    H=a0*A('.027')/tau-C0*(a0*(-rho.log()-eta)/eta)**2/u
    W=1/rho+B0*5*Lambda/(2*(k+A('.60'))*rho**2)
    assert L>H and C0/(4*b)<345 and F(1,25)-F('.03975')==F('.00025')
    gain=2*(tau*tau.log()-eta)/eta**2-beta-A('.008')
    assert gain>A('.006') and 1/(4*F('.008'))==F('31.25')
    X,S,E=geometry(n,B,*trials[n],ratio)
    d=n-1
    p=[e.phase for e in E]
    K=[[beta if i==j else zero for j in range(d)] for i in range(d)]
    def square(row,c):
        for i,x in row.items():
            for j,y in row.items():
                if i<=j: K[i][j]-=c*x*y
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
        dist=max(lo(s.src.x),lo(-maxval(X[i+1],B)),zero)
        assert (A.pi()/s.src.h)**2+A('.06')+(dist/50)**2>7*one/25
        # The boundary terms in the panel sums cancel at every cut.
        square(h[i],W*A('1e-6')+C0*A('1e-12')/w+25*(L-H)/7)
        square(mean,-(L+6*H)/7)
    for i,e in enumerate(E):
        I.measure(e,S[i],S[i+1],span(one/tau,one/rho))
        phi0,phi1=(t.sqrt() for t in e.phi)
        # Both endpoints give exactly this same signed difference.
        z=add(mult(phi1,h[i+1]),mult(-phi0,h[i]))
        charges=W*e.z
        for j,g0 in enumerate((phi0,phi1)):
            s=i+j
            rows[s]=add(rows[s],mult(-g0*e.m[j].mid(),z))
            charges+=2*C0*(e.m[j].rad()*g0)**2/v
            bounds[s]=[z+r*ratio for z,r in zip(bounds[s],e.L[j],strict=True)]
        square(z,charges)
    for row in rows:square(row,C0)
    centered=max(I.center(s,z) for s,z in zip(S,bounds,strict=True))

    assert centered<Lambda
    assert all(t>=0 for t in p)
    if n==13:assert p[0].is_zero() and p[-1].is_zero() and all(t>0 for t in p[1:-1])

    # Assemble the full signed form before taking midpoints and radii.
    square(dict(enumerate(p)),-A('.01'))
    M=[[K[min(i,j)][max(i,j)] for j in range(d)] for i in range(d)]
    for i,row in enumerate(M):
        M[i]=[x.mid() for x in row]
        M[i][i]-=sum(x.rad() for x in row)
    # Symmetric elimination in source order. The lower triangle is unused.
    pivots=[]
    for i in range(d):
        pivot=M[i][i]
        assert pivot>A('.02'),(n,i,pivot)
        pivots.append(lo(pivot))
        for j in range(i+1,d):
            for k in range(j,d):
                M[j][k]-=M[i][j]*M[i][k]/pivot
    return centered,min(pivots)

if __name__=='__main__':
    print('Python',sys.version.split()[0],'flint',flint.__version__)
    for p in (Path(__file__),root/'verification/methods/Common.py',root/'verification/methods/Rows.py',root/'verification/price/strict/matrix67.py',root/'verification/price/I67/model67.py'):
        print(sha256(p.read_bytes()).hexdigest(),p.name)
    I.analytic()
    for n,N in ((13,1),(11,2),(9,20)):
        vals=[cell(n,domain(n,N,j)) for j in range(N)]
        L=max(t[0] for t in vals)
        m=min(t[1] for t in vals)
        assert L<A({9:'.0562',11:'.0537',13:'.0532'}[n])
        assert m>A({9:'.066',11:'.060',13:'.027'}[n])
        print('groups',n,'intervals',N,'centered upper',L.str(11),'least pivot lower',m.str(11),flush=True)
    print('PASS one positive pivot test for all three phase ranges')
