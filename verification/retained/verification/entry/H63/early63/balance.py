"""Successor creation, closed coverage from a quadratic rule, no proposal files.
Requires python-flint.
The half-moment and integration formulas also appear in allocation24.py.
No files are read. An unresolved sign or depth limit is a failed certificate.
"""
from collections import Counter
import os,sys,hashlib,pathlib
if not __debug__: raise RuntimeError('Enable assertions')
print("balance.py",hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())
from math import factorial
from flint import arb as R, ctx
if not __debug__: raise RuntimeError('Run without -O, arithmetic signs must be checked.')
ctx.prec=320

def r(s): return R(str(s))
def show(name,*args): print(name,*(x.str(12) for x in args),flush=True)
pi=R.pi()
a,p,omega,tau=map(r,(".04",".17",".986","1.009"))
Y=r("9.12")
cut=(p/a).sqrt()
def phi(t): return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t): return (t/R(2).sqrt()).erfc()/2
def q(t): return Q(t/5)
def m(t): return 5*phi(t/5)/q(t)-t
def M(t): return 25-t*m(t)
def W(T,v): return q(T+v)/q(T)
def J(T,v):
    # First two moments of (v - excess)_+.
    tail=W(T,v)
    return v-m(T)+tail*m(T+v),v*v-2*v*m(T)+M(T)-tail*M(T+v)

def weights(n):
    # Polynomial relative approximation to 1/(1+u), 0<=u<=1.
    prev=[1]
    poly=[-1,2]
    for _ in range(1,n):
        poly,prev=[w+x-y for w,x,y in zip([0]+[4*c for c in poly],
                       [-2*c for c in poly]+[0],prev+[0,0])],poly
    H=sum((-1)**j*c for j,c in enumerate(poly))
    coef=[H-poly[0]]
    for y in poly[1:-1]: coef.append(-y-coef[-1])
    assert coef[-1]==-poly[-1]
    return [R(v)/H for v in coef], R(1)/abs(H)
coeff,error=weights(15)
def half(b,t):
    # Nonnegative moments, with relative error attached before signed sums.
    out=[R(0)]*3
    for i,c in enumerate(coeff):
        x=b+i*t
        m0=Q(x)/phi(x)
        m1=1-x*m0
        for j,value in enumerate((m0,m1,m0-x*m1)):
            out[j]+=c*value
    return [v/(1+R(0,error)) for v in out]
def point(t,L):
    b=t/2-L/t
    neg,pos=half(b,t),half(t-b,t)
    v0,v1,v2=[pos[i]+(-1)**i*neg[i] for i in range(3)]
    f=t*t*phi(b)*v0
    c=L*L+2*L*t*v1/v0+t*t*v2/v0
    k=f*(t/4-1/t-c/t**3)
    j=f*(R(1)/2-L/t**2-v1/(t*v0))
    return f,k,j,c

def support(s,D,lo):
    f,k,_,c=point(s,D)
    assert s>lo and f>0 and k>0
    assert (k/f)**2>R(1)/4+1/s**2+3*c/s**4
    assert lo/s*((s*s-lo*lo)/8+c/2*(1/s**2-1/lo**2)).exp()>1+(s-lo)*k/f
    return f,k
def constants():
    for t in ("1.50","3.60"):
        f=point(r(t),R(0))[0]
        assert f>r(".68")
        show("binary "+t,f)
    f,k=support(r("4.60"),R(0),r("3.60"))
    assert 2*f>r(".68")
    show("binary 4.60 and negative derivative",f,k)
    # E[(2+Z^2) P(Z)^2] = EP = 17/45 by Hermite orthogonality.
    assert R(960-270+30*3-15)/2025>r(".37777")
    # Gaussian curvature and component separation.
    assert R(46)/45>3*r(".34")
    assert r(".047")*r("5.10")<R(6)/25
    assert r(".047")*r("4.40")**2/(2*r("5.90"))<r(".08")
    assert r(".386")**2/4<r(".038")
    assert r("3.03")+r(".19")*r("8.70")+r(".386")<r("5.1")
    assert r("4.53")-r(".08")>r("4.40")
    assert r("5.25")-r(".201")>r("5.04") and r("4.89")-r(".201")>r("4.68")
    assert r("8.61")-r(".201")>r("8.40")
    assert logmass(r("10.25"),r("4.83"))-loss(r("1.25"))>r("1.25")
    assert logmass(r("27.70"),r("8.76"))<r("8.70")
    assert r("1.17")>4*sum(R((-1)**j)/(2*j+1)**2 for j in range(21))/pi
    debit=R(0)
    for t in [r("4.40"),Y]:
        for L in [r("1.25"),r("8.70")]:
            v=R(1)/2+(L+r(".90"))/t**2-(r("3.03")+r(".19")*L)/t
            debit=debit.max(r(".076")*(v.max(R(0))+r("1.17")/t**2))
    show("old relative debit",debit)
    assert debit<1-omega
    # Conditional mass and distance consequences.
    assert r(".002")-r(".00012")>r(".011")*p
    assert r(".002")-r(".00012")>(p-r(".16684"))*(1-(-r(".9")).exp())
    assert r(".002")>p*r(".01176")
    assert r(".002")-r(".00012")>r(".008")*p+p*r("1.15")/400
    assert r(".386")**2*r(".19")*(r("3.416")+r(".19")*r("8.71"))/4<1
    assert r(".002")*q(r("27.70"))>r("3.02e-11")
    assert r("27.70")/25+1/r("27.70")<r("1.15")
    assert r(".011")-r("1.15")/400>r(".008")
    show("minimum saving at zero credit",r(".002")*q(r("27.70")))
    trial_constant()

def trial_constant():
    d=r("6.1"); D=r("8.80"); h=r(".52")
    V=r(".038"); pi=R.pi(); b=r(".153"); rate=r(".5")-b
    assert h>2/d and h-2/D<r(".30")
    c=2/(d*d*R(2).exp())
    g=c+r(".30")**2/2
    j=r(".33")
    assert j>2/d
    low=c+2/(pi*rate**2*d**2)+pi*pi/(4*d*d)
    assert low<r(".217")
    for u in [1/d,1/D]:
        top=c+2*(-rate*h*d).exp()/(pi*rate**2*d**2)+(h-2*u)**2/2+r("1.17")*u*(h-2*u)+pi*pi*u*u/4
        show("harmonic envelope endpoints",low,top)
        assert top<r(".217")
    rr=(V*g+(V*j)**2/(2*(1-V))).exp()
    damp=1-pi*pi*(1+2*(pi*b).tan()**2)/(2*d*d)
    def half(P,v):
        return sum(t*w*(1 if l+k==0 else factorial(l+k)/(pi*v**(l+k+1)))
                   for k,t in enumerate(P) for l,w in enumerate(P))
    second=rr/damp*(half([g,2/d**2],rate)+half([g,r(".30")/d,1/(2*d**2)],r(".5")))
    assert damp>r(".79") and rr<r("1.003") and second<r(".40")
    assert second*damp/rr*r("1.003")/r(".79")<r(".40")
    assert tau>1+V*(r(".217")+V*r(".40")/2)
    bound=V*(r(".217")+V*r(".40")/2)
    show("new relative debit",bound)
    assert bound<r(".009")


def remote(U,d):
    def price(w,mass):
        t=d+w
        b=t/2-mass.log()/t
        assert mass>=1 and b>3 and t-b>3
        return (t*t*mass*Q(t-b)+((t-2*b)**2+4)*Q(b)+(4*t-4*b)*phi(b))
    return price(r("5.04"),1/q(U)).max(
        price(r("4.68"),q(U-r("14.51"))/q(U))+price(r("8.40"),1/q(U)))

def envelope(T,Z,A,c1,c2):
    # Exact minimum of a(Z-v)_+^2 and p+c1(A-v)_+ +c2(A-v)_+^2.
    assert 0<A<Z
    g=a*(Z-A)**2-p
    h=2*a*(Z-A)-c1
    assert h>0 and g+A*(h+A*(a-c2))>0
    if g>=0:
        j1,j2=J(T,A)
        return p+c1*j1+c2*j2+W(T,Z-cut)*(a*J(T+Z-cut,cut)[1]-p)
    assert g<0
    x=-2*g/(h+(h*h-4*g*(a-c2)).sqrt())
    assert 0<x<A
    u=A-x
    j1,j2=J(T,u)
    return ((1-W(T,u))*(p+c1*x+c2*x*x)+(c1+2*c2*x)*j1
            +c2*j2+a*W(T,u)*J(T+u,Z-u)[1])

def logmass(t,b): return (q(t-b)/q(t)-1).log()
def loss(L): return r(".386")**2*((r("3.416")+r(".19")*L)**2+1)/8
def restrict(t,T,l,h,L,H):
    # Outward restriction of source distance, offset and log ratio.
    rl=max(r("2.75").lower(),(l-r(".201")).lower(),(t-r("23.30")).lower())
    ru=min(r("4.40").upper(),(h+r(".08")).upper(),(T-r("7.50")).upper())
    l=max(l.lower(),(rl-r(".08")).lower())
    h=min(h.upper(),(ru+r(".201")).upper())
    if rl>ru or l>h: return
    low=logmass(t,rl+r("2.08"))
    high=logmass(T,ru+r("4.36"))
    assert 0<low<r("8.71")
    L=max(L.lower(),(low-loss(low)).lower())
    H=min(H.upper(),high.upper())
    if L<=H: return t,T,l,h,L,H
    assert L>H

def curve(x,D):
    # Unweighted stationary binary price. A suggestion only.
    lo,hi=r("6.1"),r("8.8")
    for _ in range(8):
        v=(lo+hi)/2
        if point(v,D)[1]>2*a*(v-x): lo=v
        else: hi=v
    return (lo+hi)/2
def test(t,T,l,h,L,H):
    mid,zmid,ell=(t+T)/2,(l+h)/2,(L+H)/2
    A=curve(zmid,ell+r(".90")/2)-zmid
    d=curve(zmid+m(mid),ell)
    assert A>0
    def off(v): return d/2+v/d-r("3.03")-r(".19")*v
    if not (r("6.10")<d<r("8.80") and off(H)>0 and off(L)<r(".52")
            and H<r(".153")*d*d): return "distance"
    def eta(t): return J(t,A)[0]/A
    D0,D1=L-eta(T).log(),H-eta(t).log()
    if not (D0>L and D1>D0 and D1-H<r(".90")): return "weight"
    b0=eta(mid).sqrt()
    f,_,j,_=point(d,ell)
    debit=remote(T,d)
    assert f>2*j>0
    gaps=[]
    joins=0
    for D in (D0,D1):
        w=j*((D-ell)/2).exp()
        k0=tau*(f-2*j+w*b0)+debit
        k1=tau*w/b0
        for z in (l,h):
            s=curve(z,D)
            K,k=support(s,D,r("4.40"))
            c1=(omega*(K+k*(s-z-A))-p)/A
            c2=omega*k/A-(omega*k/A)**2/(4*a)
            if not c1*A<=k1:
                if not p-a*(d-z-A)**2-k0>limit: return "join"
                joins+=1
            for u in (t,T):
                trial=a*((d-z)**2-2*(d-z)*m(u)+M(u))+k0+k1*eta(u)
                gaps.append((envelope(u,Y-z,A,c1,c2)-trial).lower())
    assert len(gaps)==8
    if not min(gaps)>limit: return "saving"
    assert min(gaps)>limit and A>2
    records.append((min(gaps),A,d,debit))
    counts["concave"]+=4-joins
    counts["joined"]+=joins
    return "pass"


def walk(box,depth=0):
    counts["nodes"]+=1
    assert counts["nodes"]<=650 and depth<=18
    dom=restrict(*box)
    if dom is None:
        counts["empty"]+=1
        return
    outcome=test(*dom)
    counts[outcome]+=1
    if outcome=="pass":
        counts["depth"]=max(counts["depth"],depth)
        return
    t,T,l,h,L,H=dom
    sizes=[4*(T-t)/t,h-l,H-L]
    i=2*max(range(3),key=lambda j:sizes[j].lower())
    mid=(dom[i]+dom[i+1])/2
    assert dom[i]<mid<dom[i+1]
    for k in (i+1,i):
        child=list(dom)
        child[k]=mid
        walk(tuple(child),depth+1)

def main():
    global counts,records,limit
    print("precision",ctx.prec,"relative polynomial order",len(coeff))
    constants()
    for threshold in (".002",):
        counts=Counter()
        records=[]
        limit=r(threshold)
        walk(tuple(map(r,"10.25 27.70 2.67 4.601 1.25 8.70".split())))
        n=counts["pass"]
        assert n==len(records)>0 and 2*(n+counts["empty"])==counts["nodes"]+1
        assert counts["concave"]+counts["joined"]==4*n
        print("threshold",threshold,"summary",dict(counts),"endpoint integrals",8*n)
        for column,values in zip(("saving","R","d","remote"),zip(*records)):
            show(column,min(x.lower() for x in values),max(x.upper() for x in values))
    print("PASS successor creation from one admissible region and one slope balance")
if __name__=="__main__":
    main()
