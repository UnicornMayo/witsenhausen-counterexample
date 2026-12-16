"""Rebuild the scalar form of the signed comparison in physical mass units.
Uses supplied enclosures for panel and pair data, independent final assembly."""
from pathlib import Path
import sys
from flint import arb as A,arb_mat as M,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent/'strict'))
import matrix67 as src
def outer(v,w=None):
    if w is None:w=v
    return v.transpose()*w
def inspect(B):
    ss,ee=src.edges(13,B)
    assert len(ss)==13 and len(ee)==12
    cuts=src.trial(13)[0]
    eta=A('.032');tau=1+eta;rho=1-eta
    a=A('0.04');k=A('.03975');c=A('.60')
    u,v,w,b,t=map(A,('.016','.022','.0002','.020','1.5'))
    const=tau*(1+u+v+w+b)
    C0=const/k; L=const*(1+1/t)*a*a/(k+c)
    H=a*A('.027')/tau-C0*(a*(-rho.log()-eta)/eta)**2/u
    W=1/rho+const*(1+t)*A('.055')/((k+c)*rho*rho)
    assert L>H
    assert C0/(4*b)<345
    rows=[M(1,12) for _ in range(14)]
    signed=M(1,12)
    for j,e in enumerate(ee):
        assert e.margin>(tau/rho).log()
        # unscale to absolute rank errors
        rows[j+1][0,j]=(src.g(ss[j+1].src.x)/(a*e.jump)).sqrt()
        if 2<=j<10:
            signed+=rows[j+1]*(ss[j+1].c[0]-ss[j].c[0])
    mass=[s.src.mass for s in ss]
    eps=[(rows[j+1]-rows[j])*(1/m) for j,m in enumerate(mass)]
    G=M(12,12)
    for i in range(12):G[i,i]=A('.975')
    G+=outer(signed)*A('.04')
    response=[M(1,12) for _ in range(13)]
    hermite=[[A(0)]*3 for _ in range(13)]
    for j,e in enumerate(ee):
        src.measure(e,ss[j],ss[j+1],A(1/tau).union(1/rho))
        star=eps[j+1]-eps[j]
        p0=(mass[j]*e.phi[0]).intersection(mass[j+1]*e.phi[1])
        G-=outer(star)*(W*e.z*p0)
        for h in [0,1]:
            i=j+h
            response[i]-=star*(p0*e.m[h].mid()/mass[i].sqrt())
            G-=outer(star)*(2*C0/v*(p0*e.m[h].rad())**2/mass[i])
            for r in range(3):hermite[i][r]+=tau/rho*e.L[h][r]
    for i,s in enumerate(ss):
        m=mass[i];x,y=rows[i:i+2]
        assert src.center(s,hermite[i])<A('.055')
        d1,d2=s.src.endpoints[2:]
        Arow=(x*d1+y*d2)*(1/m.sqrt())
        G-=outer(Arow*a+response[i])*C0
        G-=outer(eps[i])*(m*(W*A('1e-6')+C0*A('1e-12')/w))
        G+=outer(Arow)*L
        U,V,D=src.mesh(cuts[i],cuts[i+1],B)
        G-=(outer(x)*U+(outer(x,y)+outer(y,x))*V+outer(y)*D)*((L-H)/m)
    # Exact integer principal minors of an independent dyadic minorant, all 12 cuts.
    from flint import fmpz_mat
    scale=2**60
    def lower(p):return int((p*scale).lower().floor().unique_fmpz())
    Q=[[lower(G[i,j].mid()) for j in range(12)] for i in range(12)]
    assert all(Q[i][j]==Q[j][i] for i in range(12) for j in range(12))
    # One extra dyadic unit per entry covers midpoint rounding.
    for i in range(12):Q[i][i]+=sum(lower(-G[i,j].rad())-1 for j in range(12))
    last=1
    ds=[]
    for j in range(1,13):
        D=int(fmpz_mat([row[:j] for row in Q[:j]]).det())
        assert D>0,(B,j,ds)
        ds.append((A(D)/(scale*last)).lower())
        last=D
    assert len(ds)==12 and all(d>A('.06547') for d in ds)
    print('rebuild',B,'least lower pivot',min(ds).str(15))
for j in range(-4,4):inspect(A(j).union(j+1)*A('.000247')/4)
