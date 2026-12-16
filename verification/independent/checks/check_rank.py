"""Uniform four-rank matrix test on phase subintervals. No certificate code imported.
Run with the extracted root as argv[1]. Tests the residual quadratic form,
not the derivation of the Gaussian kernel estimates or physical localization.
"""
import json,sys
from pathlib import Path
from flint import arb as R,arb_mat as M,ctx
assert __debug__
ctx.prec=144
base=Path(sys.argv[1])/'retained'
def read(path): return json.loads((base/path).read_text())
raw=read('verification/price/I67/data/base.json')
vel=read('verification/price/I67/data/motion.json')
small=read('verification/entry/price70/basis.json')['coarse']
assert len(small)==21 and all(len(v)==92 for v in small)
assert all(u[9-i]==(-1)**(j+1)*u[i] for j,u in enumerate(small) for i in range(10))
assert all(u[10+9*(8-i)+k]==(-1)**(j+k+1)*u[10+9*i+k]
           for j,u in enumerate(small) for i in range(9) for k in range(9))
c=[list(map(R,row['coefficients'])) for row in raw['pieces']]
edges=list(map(R,raw['cuts']))
v=list(map(R,vel['cuts']))
V=[list(map(R,row)) for row in vel['cs']]
pi=R.pi()
def phi(x): return (-x*x/2).exp()/(2*pi).sqrt()
def g(x): return phi(x/5)/5
def cheb(x,n):
    p=[R(1),x]
    for j in range(2,n): p.append(2*x*p[-1]-p[-2])
    return p
def leg(x,n):
    return [x.legendre_p(j) for j in range(n)]
def dot(a,b): return sum(x*y for x,y in zip(a,b,strict=True))
def rect(n,m,f): return M([[f(i,j) for j in range(m)] for i in range(n)])
def Id(n): return rect(n,n,lambda i,j:int(i==j))
def diag(a): return rect(len(a),len(a),lambda i,j:a[i] if i==j else 0)
def T(A): return A.transpose()
# 42-point positive Gauss rule on every affine coordinate. Bernstein ellipse
# ratio 3. |Im X|<7. Action variation from its constant <10 on the ellipse.
nodes=[R.legendre_p_root(42,i,weight=True) for i in range(42)]
error=R(0,R(12*1000)/3**84)
data={}
for i in range(3,16):
    side=-1 if i<9 else 1
    moving=[(-1)**(k if side<0 else 0)*u for k,u in enumerate(V[abs(i-9)])]
    scale=R(1)
    if i in [3,15]:
        l,h=edges[i:i+2]
        scale=(R('48.78')-(l if side==1 else -h))/(h-l)
        assert 0<scale<1
    assert sum(abs(x)*3**k for k,x in enumerate(c[i]) if k)+R('.060')*sum(abs(x)*3**k for k,x in enumerate(moving))<10
    def dev(z):
        u=scale*(z+side)-side
        return dot(c[i][1:],leg(u,19)[1:]),dot(moving[1:],leg(z,len(moving))[1:])
    data[i]=[dev(R(-1)),dev(R(1))]+[dev(z) for z,w in nodes]
short_nodes=[cheb(x,9)[1:] for x in [R(-1),R(1)]+[z for z,w in nodes]]
def build(n,b):
    if n==9:
        u=b/R('3.8')
        basis=cheb(u.mid(),21)
        t=[x+R(0,j*j*u.rad()) for j,x in enumerate(basis)]
        allcoef=[dot(t,w)/10**14 for w in zip(*small)]
        q=allcoef[:10]
    else:
        q=[edges[i]+v[max(i-10,9-i)]*b for i in range(9-n//2,11+n//2)]
        if n==13: q[0],q[-1]=R('-48.78'),R('48.78')
    m=[]; mu=[]; left=[]; right=[]; ex=[]; delta=[]
    for j,(l,h) in enumerate(zip(q,q[1:])):
        assert h-l<9 and h-l>5
        if n==9:
            co=allcoef[10+9*j:19+9*j]
            assert sum(3**k*abs(u) for k,u in enumerate(co) if k)<10
            cc=co[0]
            d=[dot(p,co[1:]) for p in short_nodes]
        else:
            i=j+9-n//2
            cc=c[i][0]+b*V[abs(i-9)][0]
            d=[x+y*b for x,y in data[i]]
        left.append(cc+d[0]);right.append(cc+d[1])
        rad=(h-l)/2
        wt=[rad*g(l+rad*(1+z))*w for z,w in nodes]
        mass=sum(wt)+error
        assert mass>0
        m.append(mass)
        mu.append(cc+(dot(wt,d[2:])+error)/mass)
        ex.append((sum(w*z for w,(z,_) in zip(wt,nodes))+error)/mass)
        delta.append(rad)
    # Each column corresponds to unit x on one cut. Form the full Schur
    # complement after eliminating means, with no extension from 11 to 13.
    gap=[s-r for s,r in zip(left[1:],right[:-1])]
    assert min(gap)>5
    d=[v-u for u,v in zip(mu,mu[1:])]
    assert min(d)>5
    rank=[(25*g(q[j+1])/jump).sqrt() for j,jump in enumerate(gap)]
    L=rect(n,n-1,lambda i,j:rank[j]/m[i].sqrt() if i==j+1 else 0)
    H=rect(n,n-1,lambda i,j:rank[j]/m[i].sqrt() if i==j else 0)
    theta=H-L
    motion=diag([v*(1+x) for v,x in zip(delta,ex)])*L+diag([v*(1-x) for v,x in zip(delta,ex)])*H
    u=[z/2+(m[i]/m[i+1]).log()/z for i,z in enumerate(d)]
    w=[z/2-(m[i]/m[i+1]).log()/z for i,z in enumerate(d)]
    X=rect(n-1,n,lambda i,j:phi(u[i]).sqrt() if i==j else 0)
    Y=rect(n-1,n,lambda i,j:phi(w[i]).sqrt() if i+1==j else 0)
    motionpair=Y-X
    odds=motionpair*theta
    B=motion/25-T(diag(u)*X+diag(w)*Y)*diag([R('.461')*z-R('.875') for z in d])*odds
    hess=Id(n)/R('27.5')+T(motionpair)*motionpair/R('.285')
    central=M([[x if n//2-2<=j<n//2+2 else R(0) for j,x in enumerate(rank)]])
    free=R('.9015')*Id(n-1)-R('.015')*T(theta)*theta-R('1.5')*T(odds)*diag(d)*odds-T(B)*hess.inv()*B
    return free+R('.48')*T(central)*central,free
def positive(A):
    n=A.nrows()
    # Symmetric midpoint minus a diagonal row-sum radius bound.
    p=[[A[min(i,j),max(i,j)].mid() for j in range(n)] for i in range(n)]
    for i in range(n):
        p[i][i]-=sum(A[min(i,j),max(i,j)].rad() for j in range(n))
    piv=[]
    for i in range(n):
        if not p[i][i]>0: return False
        piv.append(p[i][i].lower())
        for k in range(i+1,n):
            for j in range(k,n):
                p[k][j]-=p[i][k]*p[i][j]/p[i][i]
    return min(piv)
def prove(n,begin,end,depth=0):
    assert depth<18
    try:
        A,free=build(n,begin.union(end))
        p=positive(A)
        if p:
            return 1,p,depth
    except (AssertionError,ZeroDivisionError,ValueError):
        pass
    mid=(begin+end)/2
    a,l,h=prove(n,begin,mid,depth+1)
    b,r,k=prove(n,mid,end,depth+1)
    return a+b,min(l,r),max(h,k)
# For the 9-panel family bound a joint form before eliminating means.
# Taylor in one real phase variable with frozen quadrature errors. For
# each actual phase choose the three errors per panel at their true
# values there, hold them constant on the entire local box and use the
# same bounds for every such choice.
from flint import arb_series as S,arb_poly as P
ctx.cap=5
Tcoef=cheb(P([0,R(5)/19]),21)
coefficients=[dot(Tcoef,r)*(R(1)/10**14) for r in zip(*small)]
def joint9(z):
    def at(p):
        v=S([0])
        for x in p.coeffs()[::-1]: v=v*z+x
        return v
    q=[at(p) for p in coefficients[:10]]
    mass=[]; mu=[]; ex=[]; rad=[]; low=[];high=[]
    for i in range(9):
        a,b=q[i:i+2]
        h=(b-a)/2
        assert h[0]>2 and h[0]<R('4.5')
        row=[at(p) for p in coefficients[10+9*i:19+9*i]]
        assert sum(3**k*abs(x[0]) for k,x in enumerate(row) if k)<10
        dv=[dot(row[1:],v0) for v0 in short_nodes]
        low.append(row[0]+dv[0])
        high.append(row[0]+dv[1])
        w=[g(a+h*(1+u))*h*v0 for u,v0 in nodes]
        m=sum(w)+error
        assert m[0]>0
        mass.append(m);rad.append(h)
        mu.append(row[0]+(dot(w,dv[2:])+error)/m)
        ex.append((sum(v0*u for v0,(u,_) in zip(w,nodes))+error)/m)
    mat=[[S([0]) for _ in range(17)] for _ in range(17)]
    def term(a,b,c):
        for i,x in a.items():
            for j,y in b.items():
                u=x*y*c/2
                mat[i][j]+=u
                mat[j][i]+=u
    for i in range(17):
        mat[i][i]+=R('.9015') if i<8 else R(10)/11
    r=[]
    for i in range(8):
        jump=low[i+1]-high[i]
        assert jump[0]>5
        r.append((25*g(q[i+1])/jump).sqrt())
    cut={i:r[i] for i in range(2,6)}
    term(cut,cut,R('.48'))
    th=[]
    for i in range(9):
        ti={}; mov={}
        if i:
            ti[i-1]=-r[i-1]/mass[i].sqrt()
            mov[i-1]=-ti[i-1]*rad[i]*(1+ex[i])
        if i<8:
            ti[i]=r[i]/mass[i].sqrt()
            mov[i]=ti[i]*rad[i]*(1-ex[i])
        term(ti,ti,R('-.015'))
        term(mov,{8+i:1},R('-.4'))
        th.append(ti)
    for i in range(8):
        d=mu[i+1]-mu[i]
        assert d[0]>5
        gap=(mass[i]/mass[i+1]).log()/d
        l=d/2+gap; h=d/2-gap
        x=phi(l).sqrt();y=phi(h).sqrt()
        assert x[0]>0 and y[0]>0
        a0={8+i:-x,9+i:y}
        t0={j:th[i+1].get(j,0)*y-th[i].get(j,0)*x for j in set(th[i])|set(th[i+1])}
        term(a0,a0,R(25)/R('.285'))
        term(t0,t0,R('-1.5')*d)
        term(t0,{8+i:x*l,9+i:y*h},10*(R('.461')*d-R('.875')))
    return mat
def nine(a,b,depth=0):
    assert depth<18
    mid=(a+b)/2; rad=(b-a)/2
    # Use constant and linear terms, paying for every higher term.
    try:
        if depth>=6:
            outer=joint9(S([a.union(b),rad]))
            center=joint9(S([mid,rad]))
            def envelope(i,j):
                p=center[i][j]
                return R(0,sum(abs(p[k]) for k in [2,3])+abs(outer[i][j][4]))
            err=rect(17,17,envelope)
            assert all(v.is_finite() for v in err.entries())
            piv=[]
            for sign in [-1,1]:
                val=rect(17,17,lambda i,j:center[i][j][0]+sign*center[i][j][1])+err
                u=positive(val)
                if not u: break
                piv.append(u)
            if len(piv)==2: return 1,min(piv),depth
    except (AssertionError,ZeroDivisionError,ValueError):
        pass
    c,p,h=nine(a,mid,depth+1)
    d,r,k=nine(mid,b,depth+1)
    return c+d,min(p,r),max(h,k)

for n,width in [(13,'.000247'),(11,'.060'),(9,'3.38')]:
    pad=[0]*(n//2-2)
    direction=M([pad+[1,3,3,1]+pad])
    free=build(n,R(0))[1]
    negative=(direction*free*T(direction))[0,0]
    assert negative<0
    print(n,'panels, unpriced form on central vector at zero',negative.str(12),flush=True)
    count,pivot,depth=nine(-R(width),R(width)) if n==9 else prove(n,-R(width),R(width))
    print('price .48, full signed interval, boxes, min pivot, depth',count,pivot.str(10),depth,flush=True)
print('PASS uniform positivity for four-rank comparison')
