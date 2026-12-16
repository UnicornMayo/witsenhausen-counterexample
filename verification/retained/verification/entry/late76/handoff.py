"""A different enclosure for the mass and cost inputs on the central interval.
No switch estimates or slope of the next branch used."""
from ranks import *
ctx.prec=206
lines=(root/'cover62.log').read_text().splitlines()
_,_,_,_,arms=next(json.loads(t[4:]) for t in lines if t.startswith('ROW [4,-57000,57000,'))
probes={int(t.split()[2]):json.loads(t.split(' ',3)[3]) for t in lines if t.startswith('before separation ')}
def read(x):
    if isinstance(x[0],int):
        assert len(x)==2 and x[0]<=x[1]
        return iv(R(x[0]),R(x[1]))/10**9
    return [read(y) for y in x]
def hazard(t):return density(t)/tail(t)
p=r('.057'); k=r('1.00493'); de=r('.00031')
u,v=right[4][0],right[4][1]
assert abs(u-r('31.97209689073855'))<r('1e-12') and data[4]['speed']=='1.237178024180'
theta=k*pm(p)+pm(de)
assert abs(theta)<r('.060')
A,B=r('9.02546627'),r('.46110')
z0,z1=r('4.14635629'),r('.04701')
# log M/q(Q) differs from log q(l)/q(Q) by -log(1+q(T)/M).
for o,row in zip((1,-1),read(arms)):
    q0,qr,s0,sr,err,d,mid,ell,x,mean,m,cols,free,after,E,z,T=row
    h,ratio,sigma,own,price=read(probes[o])
    assert r('3.946')<z<r('4.611') and r('31.66')<T<r('32.52')
    assert r('24.10')<x[3]<r('24.25') and r('27.75')<mean[3]<r('27.90')
    assert r('-.030')<m[4][0]<r('.24') and m[4][1]<r('.000850')
    assert d[3]-m[3][0]>r('7.3105') and E<r('.079') and price<r('.079')
    assert h*ratio+own+r('1e-7')<r('.079')
    start=lo(x[3]);length=lo(d[3]/2-mid[3]+z)
    cap=1/(tail(start)/tail(start+length)-1)
    assert cap<r('.00016007')
    Y=s0[4]-u+z0+err[7]+(o*sr[4]-(v-z1)*k)*pm(p)-(v-z1)*pm(de)
    assert abs(Y)<r('.00265')
    l0=q0[3]; f=o*qr[3]; Qmin=lo(u+v*theta)
    assert Qmin>r('31.66') and f>0 and v*Qmin/25>B
    convex=(v*k)**2*(1-50/Qmin**2)-f*f
    assert convex>0
    def residual(t,s):
        # monotonicity in the interlocked phase correction and the cut residual
        e=s*de
        y=hi(err[3]) if s==-1 else lo(err[3])
        return (tail(l0+f*t+y)/tail(u+v*(k*t+e))).log()-A-B*(k*t+e)
    top=max(hi(residual(t,1)) for t in (-p,p))
    slope=k*(v*hazard(u-v*de)-B)-f*hazard(l0+hi(err[3]))
    bot=lo(residual(Z,-1)-abs(slope)*p-(1+cap).log())
    L=iv(bot,top)
    show('wing, scaled second derivative lower, mu error and log-mass range',o,lo(convex),mag(Y),bot,top)
    assert mag(L)<r('.00324')
    # Move Q to mu+4.15 with a single hazard in [0,1.34], affine in that hazard.
    for j in (Z,r('1.34')):
        V=A+j*(r('4.15')-z0)+(B-j*z1)*theta+L+j*Y
        assert r('8.99')<V<r('9.07')
    # Use the shared pressure and site ratio. Keep the dependence on z and H.
    c=2*a; t=r('.219')
    out=c*r('6.35')*cap+r('2e-7')
    assert sigma.overlaps(cols[4][1]) and lo(sigma)>0 and own<r('.00042')
    w=z+(h+pm(out))/c
    assert w>0 and ratio-sigma*w>0 and ratio>t
    trial=r('.01849597')+c*t*z0+(r('.000192')+c*t*z1)*theta
    def low(x):
        return lo(h)*lo(ratio)+c*t*x-a*hi(sigma)*(x+(lo(h)+out)/c)**2
    bottom=min(lo(low(t0)) for t0 in (lo(z),hi(z)))
    top=hi(h)*(hi(ratio)-t)+t*out+a*t*t/lo(sigma)
    D=iv(bottom,hi(top))+own+pm(r('1e-7'))-trial
    P=lo(D+trial-c*t*z)
    show('wing, trace residual lower and upper, unconditional-on-departure price lower',o,lo(D),hi(D),P)
    assert mag(D)<r('.00195') and P>r('.007')
print("PASS central mass and trace measurements before departure, both wings and full phase bracket")
