"""Quadratic forms. Bridge.py supplies the scalar model S."""
import json,hashlib
from flint import arb as A
def get(path,h):
    content=path.read_bytes()
    assert hashlib.sha256(content).hexdigest()==h
    return json.loads(content)
def edge(l,r,x):
    d=r['mu']-l['mu']; jump=r['left']-l['right']
    w=(l['mass']-r['mass'])/d
    u=d/2+w;v=d/2-w
    k=(2*A.pi()).sqrt().sqrt()
    lf=(-u*u/4).exp()/k;rf=(-v*v/4).exp()/k
    m=A('.461')*d-A('.875')
    j=(A('.04')*jump).sqrt().inv()
    return dict(d=d, D=jump, lf=lf,rf=rf,ml=m*u,mr=m*v,
      wl=(l['facR']/2).exp()*j,wr=(r['facL']/2).exp()*j,r=(-x*x/100).exp()*j/(k*A(5).sqrt()))
def pivot(M):
    B=[r[:]for r in M]
    out=[]
    for i in range(len(M)):
        x=B[i][i]
        if x<0:return x.upper()
        assert x>0
        out.append(x.lower())
        for j in range(i+1,len(M)):
            for l in range(i+1,len(M)):
                B[j][l]-=B[j][i]*B[i][l]/x
    return min(out)
def crossing(p,q,e,prev,nxt=None,eps='.001'):
    # Coordinates (s,ell,w,z,t), deleting ell if terminal.
    n=5 if nxt else 4
    M=[[S() for j in range(n)] for i in range(n)]
    def scale(a,c):return {i:v*c for i,v in a.items()}
    def add(a,b):return {i:a.get(i,0)+b.get(i,0) for i in (a.keys()|b.keys())}
    def prod(a,b,c):
        for i,u in a.items():
            for j,v in b.items():M[i][j]+=u*v*c
    def sym(a,b,c):
        prod(a,b,c);prod(b,a,c)
    def sq(a,c):prod(a,a,c)
    def charge(w,z,u,C,sign):
        a,b,c,d,e=C
        sq(w,sign*a);sq(z,sign*b);sq(u,-sign*c)
        sym(u,w,sign*d);sym(u,z,sign*e)
    s,w,z,t=[{i:series(1)}for i in (0,n-3,n-2,n-1)]
    ell={1:series(1)} if nxt else {}
    rho=e['wl']/e['wr']
    F=e['rf']*e['rf']
    H=p['h']*(1-p['a1'])
    h=q['h']*(1+q['a1'])
    r=add(s,ell)
    g=add(r,scale(w,rho))
    sq(s,(A('.9495')-A(eps))/(e['wr']*e['wr']))
    sq(t,A(25)/A('27.5')-A(eps))
    sq(r,A('-.015'))
    sq(add(t,scale(z,-rho)),25*F/A('.285'))
    sq(g,A('-1.5')*e['d']*F)
    sym(g,add(scale(t,e['mr']),scale(z,rho*e['ml'])),-5*F)
    sym(s,add(scale(t,h),scale(z,H*rho)),A('-.2'))
    charge(w,z,scale(s,rho),prev,1)
    if nxt:charge(scale(r,-1),t,scale(ell,-1),nxt,-1)
    return M
def par(*args):
    return tuple(series(k) for k in args)
