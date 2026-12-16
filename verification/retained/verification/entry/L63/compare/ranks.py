"""Directed enclosure of the physical-to-trial comparison on the complete disjoint union."""
from pathlib import Path
import json,hashlib,os
from flint import arb as R,arb_poly as Poly,ctx
ctx.prec=174
if not __debug__: raise RuntimeError('Enable assertions')
src=Path(__file__).resolve().with_name('basis.json')
v=src.read_bytes()
assert hashlib.sha256(v).hexdigest()=="16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9"
# Only the prescribed comparison polynomials are inherited.
orig=json.loads(v)
data={'coarse':orig['coarse'],'affine':orig['affine'],'regions':[]}

p=src.parent.parent/'physical'/'cover62.log'
log=p.read_text()
print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
assert 'CLOSED physical rows before 7.25' in log and "'raised': 0" in log
rows=[json.loads(x[4:]) for x in log.splitlines() if x.startswith('ROW ')]
probes=[json.loads(x.split(" ",3)[-1]) for x in log.splitlines() if x.startswith('before separation ')]
assert len(probes)==2 and all(t[0] in (4,3) for t in rows)
for n,l,u in [(4,-162000,1650000),(3,-12000,3670000)]:
    for m,a,b,v,d in rows:
        if n!=m:continue
        assert a==l and a<b and (v is None)==(d is None)
        l=b
        if v:
            v[0]=max(v[0],a*1000)
            v[1]=min(v[1],b*1000)
            assert v[0]<=v[1]
    assert l==u
    alive=[row[3] for row in rows if row[0]==n and row[3]]
    print("measured",n,"total",sum(t[0]==n for t in rows),"remain",len(alive),"range",min(v[0] for v in alive),max(v[1] for v in alive))
    assert all((-400000 if n==4 else 915000000)<=v[0] and v[1]<=(918000000 if n==4 else 3258000000) for v in alive)
core,=[t for t in rows if t[:3]==[4,-57000,57000]]
assert core[3] and core[4]
data['central']=core[4]
def r(x):return x if isinstance(x,R) else R(str(x))
def h(x,y):return r(x).union(r(y))
def pm(x):return R(0,r(x))
def hi(x):return x.upper()
def lo(x):return x.lower()
def ab(x):return hi(abs(x))
def q(x):return (x/R(50).sqrt()).erfc()/2
def g(x):return (-x*x/50).exp()/(R.pi()*50).sqrt()
def gg(x):return h(g(ab(x)),g(lo(abs(x)).max(R(0))))
def mu(x):
    if isinstance(x[0],int):return h(*x)/10**9
    return [mu(y) for y in x]
def show(*v):print(*(x.str(7) if isinstance(x,R) else x for x in v),flush=True)
def bounds(*v):print(*((x.lower().str(7),x.upper().str(7)) if isinstance(x,R) else x for x in v),flush=True)
P=[Poly([1]),Poly([0,1/r("3.8")])]
for _ in range(2,len(data["coarse"])):P.append(2*P[1]*P[-1]-P[-2])
for i,v in enumerate(data['coarse']):
    for j in range(10):assert v[j]==(-1)**(i+1)*v[9-j]
    for j in range(9):assert v[10+9*j]==(-1)**(i+1)*v[10+9*(8-j)]
C=[sum(t*j for t,j in zip(P,col))*r("1e-14") for col in zip(*data["coarse"])]
Q=C[:10];C=C[10:91:9]
a=data['affine']
A=[Poly([r(x),r(y)]) for x,y in zip(a['cuts'],a['speed'])]
c=[r(x[0]) for x in a["actions"]]
s=r("1.00493")
def delta(P,b,arm):return P.derivative()(b+pm(arm))
def pay(lo_x,H):
    # left density divided by mass, upper at the largest start and shortest length
    return g(lo_x)/(q(lo_x)-q(lo_x+H))
def rel(x,y,w,t):
    H=lo(y)-hi(x)
    assert H>0
    def term(d,e):
        return pay(hi(d),H)*e*((ab(d)+e)*e/25).exp()
    return term(x,w)+term(-y,t)
def masslog(l,D,w,arm,tau):
    # l is the polynomial inner endpoint; w its enclosure error
    f=A[4];g0=l[0];u0=f[0];g1=l[1];u1=s*f[1]
    x=pm(arm)*f[1]
    b=ab((l-Poly([g0]))(D)+w)
    a1=ab(D*u1+x)
    rem=h(-b*b/50,a1*a1/50)
    return ((q(g0)/q(u0)).log()-r('9.02546627')
            +(Poly([0,g(u0)/q(u0)*u1-r(".46110")*s])-(l-Poly([g0]))*(g(g0)/q(g0)))(D)-g(g0)/q(g0)*w
            +pm(arm*(g(u0)/q(u0)*f[1]-r('.46110')))+rem-h(0,r(tau)))
def gap(o,B,m,v,e,p):
    # m+beta*v+e - p(o*beta).
    u,w=lo(B),hi(B)
    return h(m+u*v-p(o*u),m+w*v-p(o*w))+e+pm((w-u)**2*ab(p.derivative().derivative()(o*B))/8)

def calc(i,row):
    N,_,_,b,raw=row
    B=mu(b)
    Y=[]
    for o,G in zip((1,-1),mu(raw)):
        m,v,x,y,p,d,k,l,t,u,mom,col,free,switch,price,alpha,end=G
        n=len(d)
        assert n==(N if o==1 else 4) and len(m)==len(v)==n and len(y)==n+1 and len(p)==2*n
        dd=[gap(o,B,m[j],v[j],p[j],Q[j+5]) for j in range(n)]
        dw=[gap(o,B,x[j],y[j],p[n+j-1] if j else r(0),C[j+4]) for j in range(n+1)]
        Y.append((dd,dw,[a[0] for a in mom],alpha,price,mom[-1][1]))
    arm=r('.00096')
    bb=B+pm(arm)
    assert ab(bb)<r("3.8")
    assert abs(bb)>r(".055")
    D=r(0);N0=r(0)
    signs=[r(0),r(0)];mass=[];width=[];orig=[]
    for o,(x,w,v,alpha,p,var) in zip((1,-1),Y):
        z=o*bb
        F=Q[5:];J=C[4:]
        X=[P(z) for P in F]
        errs=[]
        for j,t in enumerate(x):
            assert (J[j+1]-J[j])(z)>0
            d=t
            der=F[j].derivative()(z)
            assert der>0
            errs.append(ab(d)+arm*hi(der))
            A0=(J[j+1]-J[j])
            gx=gg(X[j]+pm(errs[-1]))
            N0+=A0(z)*gx
            D+=A0(z)*gg(X[j])*der-pm(ab(A0.derivative()(z))*hi(gx)*errs[-1])
            for k,sg in enumerate((-1,1)):
                e=d-o*sg*arm*der
                f=e*gg(X[j]+h(0,e))
                signs[k]+=o*(J[j+1]-J[j])(z)*f
        errs+= [r(0)]*(5-len(errs))
        orig.append((X[0],errs[0]))
        for j in range(4):
            mass.append(rel(X[j],X[j+1],errs[j],errs[j+1]))
        for j,t in enumerate(w):
            dif=t+pm(arm*ab(J[j].derivative()(z)))
            width.extend([ab(dif),ab(dif+v[j])])
        if len(x)==4:
            d0=(F[4]-J[4])(z)-w[4]+pm(arm*ab(J[4].derivative()(z)))
            assert d0<alpha,(i,o,d0,alpha)
        assert all((C[j+1]-C[j])(bb)>0 for j in range(8))
        if len(x)==3:
            assert o==1
            d0=pm(arm*ab(J[3].derivative()(z)))-w[3]
            H=(F[3]-J[3])(z)+d0
            d=(J[4]-J[3])(z)+d0
            r0=X[3];r1=X[4];l=(F[3]-F[2])(z)
            L=(((q(lo(r0)-lo(l))/q(lo(r0)))-1)*r('.98')).log()
            M=(((q(hi(r0)-hi(l))/q(hi(r0)))-1)*r('1.02')).log()
            Am=q(hi(r0))-q(lo(r1))
            W=M-(1-q(lo(r1))/q(hi(r0))).log()
            bounds("short",i,bb,r0,H,d,L,W,alpha)
            assert abs(d-r('7.70'))<r('.21') and Am>r('8e-9')
            assert L>r('6.621')
            assert var*(1+(-L).exp())<r('.002') and r('.26')*(-L).exp()<r('.001')
            assert p<r('.09') and v[3]>r('-.05') and v[3]<r('.26')
            assert (J[3]-J[2])(z)-d0-r('.21')>r('6.7')
            assert hi(l)+errs[2]<r('8.5')
            # prior trial span
            assert ab((C[8]-C[0])(bb))+r('.42')<70
            assert bb>r('.914') and bb<r('3.38') and r('25.232')<r0<r('28.004')
            assert r('3.883')<H<r('4.004') and alpha>r('3.681') and L>r('6.638') and W<r('7.617')

    mass.append(rel(-orig[1][0],orig[0][0],orig[1][1],orig[0][1]))
    bounds("ratio",i,N0/D,D)
    assert D>r('.984') and r('.925')<N0/D<r('1.041')
    assert ab(bb)<r('3.38')
    show("region",i,lo(signs[0]),-hi(signs[1]),max(hi(t) for t in mass),max(hi(t) for t in width))
    assert signs[0]>r('.000060') and signs[1]<-r('.000060') and max(hi(t) for t in mass)<r('.01155')
    assert max(hi(t) for t in width)<r('.183')
    return lo(signs[0]),-hi(signs[1]),max(hi(t) for t in mass),max(hi(t) for t in width),lo(D)
def noncentral():
    checks=[calc(i,row) for i,row in enumerate(rows) if row[3] and row!=core]
    assert len(checks)==34 and min(t[4] for t in checks)>r("1.0016")
    assert min(min(t[0] for t in checks),min(t[1] for t in checks))>r(".000432")
    assert max(t[2] for t in checks)<r(".01038") and max(t[3] for t in checks)<r(".17965")
    show('uniform noncentral',min(t[0] for t in checks),min(t[1] for t in checks),max(t[2] for t in checks),max(t[3] for t in checks),min(t[4] for t in checks))
    print("PASS noncentral measurement, phase and completion interfaces")
