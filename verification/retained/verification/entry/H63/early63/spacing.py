"""Successor spacing without stored trial or support parameters."""
from prices import *
from functools import lru_cache
from collections import Counter
from pathlib import Path
import hashlib,math
threshold=n(".00023908")
p0=n(".34"); t0=n("4.4"); trial=n("1.009001"); fee=n(".00067")
counts=Counter(); failures=[]; minima={}
def record(k,x):
    minima[k]=x.lower().min(minima[k]) if k in minima else x.lower()
@lru_cache(None)
def point(d,l):
    return f(r(d),r(l))
@lru_cache(None)
def level(l):
    x,y=Fr(5),Fr(8)
    for i in range(17):
        mid=(x+y)/2
        if multiple*point(mid,l)[0]>p0:x=mid
        else:y=mid
    assert multiple*point(x,l)[0]>p0
    return x
def high(l,L,z):
    k0,k1=level(l),level(L)
    assert k1>=k0
    s=2*a*(r(k1)-r(z)).max(R(0))
    # Log-affine lower over the trapezoid, sufficient for H.
    for h,k in [(l,k0),(L,k1)]:
        if not multiple*point(Fr("4.4"),h)[0]>p0*(s*(r(k)-t0)/p0).exp():
            return None
    return r(k0),r(k1)
def distance(rows,dlo,dhi,c):
    # Propose a common center via the concave lower envelope.
    left,right=float(dlo)+1.e-7,float(dhi)-1.e-7
    if left>=right:return None
    v=(left+right)/2
    for step in range(3):
        u,p,q=map(float,f(n(v),c))
        data=[(float(C),float(mu),float(trial)*u*math.exp(p*float(h)+q*float(y)))
              for C,mu,h,y in rows]
        lo1,hi1=left,right
        for i in range(28):
            x=(lo1+hi1)/2
            factor=math.exp(p*(x-v))
            value,deriv=min((C-.04*(x-mu)**2-U*factor,-.08*(x-mu)-p*U*factor) for C,mu,U in data)
            if deriv>0:lo1=x
            else:hi1=x
        v=(lo1+hi1)/2
    return n(v)
def assess(case,t,T,z,Z,l,L):
    R0,D0=map(Fr,("4.15" if case==0 else "4.40","8.60" if case else "8.06"))
    # Retain only the positive part under the tilted Gaussian domination.
    mstar=max(Fr("7.50" if case==0 else "15.20"),t-R0)
    slope=n(".047")
    X=r(mstar)-25*n("5.22")*slope
    u=r(R0)
    val=slope*(25*(den(X)-den(X+u))-X*(q(X)-q(X+u)))/(q(X-n("2.08"))-q(X+u))
    bound=min(Fr(".080"),Fr(int((10000*val).upper().ceil().unique_fmpz()),10000))
    assert val<r(bound)
    rlo=max(Fr("2.75"),z-Fr(".201")); rhi=min(R0,Z+bound)
    m,M=map(Fr,("7.50","15.20") if not case else ("15.20","23.30"))
    if rlo>rhi or T<rlo+m or t>rhi+M:return "outside"
    if ratio(r(T),r(rhi)+n("4.36"))<r(l):return "outside"
    if ratio(r(t),r(rlo)+n("2.08"))-n(".386")**2*((n("3.416")+n(".19")*r(L))**2+1)/8>r(L):return "outside"
    W0=D0-min(bound,R0-z)
    W=r(W0);lc=(l+L)/2
    A0,gd,gL=point(W0,lc)
    top=point(W0,L)[0]
    G=multiple*(W/4-1/W)*top
    assert top<n(".053") and G<n(".111")
    assert W0>=Fr("7.98") and W0<=Fr("8.81") and W0-z<=Fr("5.93")
    pair=high(l,L,z)
    if not pair:return "support"
    k0,k1=pair
    t,T,z,Z,l,L,c=map(r,(t,T,z,Z,l,L,lc))
    diff=(k1-k0)/2
    def root(ell,b):
        v=n("3.03")+n(".19")*ell+b
        return v+(v*v-2*ell).sqrt()
    lb=n("6.10")+n(".06")*(T-n("10.25"))
    lb=lb.max(root(L,R(0))).max((L/n(".153")).sqrt())
    ub=n("8.8").min(root(l,n(".52")))
    if not lb+diff<ub-diff:return "trial"
    rows=[]
    for y,K,h in [(l,k0,-diff),(L,k1,diff)]:
        A=multiple*A0*(1+gL*(y-c))
        if not A>0:return "wide"
        for x in (z,Z):
            for u in (t,T):
                mean=x+moments(u)[0]
                C=integrated(u,x,mean,fee,K,A,G,W)
                rows.append((C,mean-h,h,y-c))
    d=distance(rows,lb+diff,ub-diff,c)
    if d is None:return "trial"
    d1,d2=d-diff,d+diff
    assert d1>n("6.10") and d2<n("8.80") and d1>n("6.10")+n(".06")*(T-n("10.25"))
    assert d1/2+L/d1-n("3.03")-n(".19")*L>0 and d2/2+l/d2-n("3.03")-n(".19")*l<n(".52")
    assert L/d1**2<n(".153")
    rem=remote(T,d1)
    if not rem<n(".000635"):return "remote"
    F,p,dL=f(d,c)
    values=[C-a*(d-m)**2-trial*F*(p*h+dL*y).exp() for C,m,h,y in rows]
    low=min(v.lower() for v in values)
    if low>threshold:
        record("spacing",low)
        record("remote slack",n(".000635")-rem)
        record("A lower",d1/2+L/d1-n("3.03")-n(".19")*L)
        record("A slack",n(".52")-(d2/2+l/d2-n("3.03")-n(".19")*l))
        counts["vertices"]+=len(rows)
        counts["case"+str(case)]+=1
        return "pass"
    return "margin"
def walk(box,depth=0):
    code=assess(*box)
    counts[code]+=1
    if code in ("outside","pass"):
        counts["depth_max"]=max(depth,counts["depth_max"])
        return
    if depth==18:
        failures.append((code,tuple(map(float,box))))
        if len(failures)>4:raise ValueError(failures[:3])
        return
    widths=[(box[2*i+2]-box[2*i+1])/v for i,v in enumerate([Fr(3),Fr(".80"),Fr("1.1")])]
    i=5 if code in ("wide","trial") else 1+2*widths.index(max(widths))
    m=(box[i]+box[i+1])/2
    walk(box[:i+1]+(m,)+box[i+2:],depth+1)
    walk(box[:i]+(m,)+box[i+1:],depth+1)
if __name__=="__main__":
    for name in ("spacing.py","prices.py","binary.py"):
        print(name,hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest())
    assert ctx.prec==320
    geometry()
    for i,row in enumerate(["10.25 19.35 2.67 4.351 1.25 5.63","17.95 27.70 2.67 4.601 1.25 8.53"]):
        walk((i,*map(Fr,row.split())))
        print(i,counts,"failures",failures[:2],flush=True)
    for k,v in minima.items():show(k,v)
    print("generated log endpoints",level.cache_info())
    assert minima["spacing"]>n(".00025439")
    assert counts['outside']+counts['pass']<=150
    assert not failures and counts["vertices"]==8*counts["pass"] and minima["spacing"]>threshold
    print("PASS generated support and minimax trial")
