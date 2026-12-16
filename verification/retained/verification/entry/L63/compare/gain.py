"""No trial basis, outward separation or displaced derivatives needed."""
from pathlib import Path
import json,os
from flint import arb as R,ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=160
def q(x): return (x/R(50).sqrt()).erfc()/2
def lo(x):return x.lower()
def hi(x):return x.upper()
def r(x):return R(str(x))
def box(x):
    if isinstance(x[0],int):return R(x[0]).union(R(x[1]))/10**9
    return [box(z) for z in x]
def show(*args):print(*(x.str(12) if isinstance(x,R) else x for x in args))
s=(Path(__file__).parent.parent/'physical'/'cover62.log').read_text()
assert 'CLOSED physical rows before 7.25' in s and "'raised': 0" in s
probes=[(int(x.split()[2]),json.loads(x.split(' ',3)[-1])) for x in s.splitlines() if x.startswith('before separation ')]
assert [i[0] for i in probes]==[1,-1]
row,=[json.loads(t[4:]) for t in s.splitlines() if t.startswith('ROW [4,-57000,57000,')]
data=row[4]
assert len(data)==2
for o,row in zip((1,-1),data):
    cut,cut_v,site,site_v,radius,d,k,ell,x,u,m,cols,free,after,price,alpha,end=box(row)
    assert r(27.75)<u[3]<r(27.90) and r(24.10)<x[3]<r(24.25)
    assert r(3.946)<alpha<r(4.62) and r(31.66)<end<r(32.52)
    assert r(-.030)<m[4][0]<r(.24) and m[4][1]<r(.0009)
    assert row[10][4][3][1]<=8000
    assert d[3]-m[3][0]>r(6.90) and price<r(.079)
    assert r(7.50)<d[3]<r(7.53) and r(6.24)<ell[3]<r(6.38)
    assert m[3][1]<r(.00151) and d[3]+d[2]-m[2][0]>14
    # Increasing hazard gives the adverse corner for the true relative mass.
    left=lo(x[3]); length=lo(d[3]/2-k[3]+alpha)
    tail=1/(q(left)/q(left+length)-1)
    assert tail<r(.00017)
    # The displacement is in oriented beta o*beta, both ranges in [-.057,.057].
    a=cut[3]+radius[3]
    c=site[4]+radius[7]+r(4.15)
    f=o*cut_v[3]
    g=o*site_v[4]
    b=r(.057)
    z=R(0,b)
    l=a+z*f
    h=c+z*g
    assert l>0 and h>l and g>0 and f>0
    # Gaussian hazard satisfies x/25 <= gamma(x)/q(x) <= x/25+1/x for x>0.
    growth=h*g/25-(l/25+1/l)*f
    assert growth>0
    lower=(q(a-b*f)/q(c-b*g)).log()-(1+tail).log()
    upper=(q(a+b*f)/q(c+b*g)).log()
    assert lower>r(8.99) and upper<r(9.07)
    show('wing',o,'ray ratio',tail,'growth',lo(growth),'log',lo(lower),hi(upper))
    show('last support',lo(m[4][0]),hi(m[4][0]),'earlier distance',lo(d[3]-m[3][0]))
    show('mean',lo(u[3]),hi(u[3]),'endpoint offset',lo(alpha),hi(alpha),'price upper',hi(price))
    H,rho,sigma,V,_=box(dict(probes)[o])
    assert r(.2151)<H<r(.2165) and r(.3582)<rho<r(.36085)
    assert r(.03105)<sigma<r(.0322) and V<r(.00042)
    assert sigma.overlaps(cols[4][1])
    # The early gain applies even at an endpoint inside a continuous branch.
    assert V<r(.00042) and d[3]-m[3][0]>r('7.3105')
    assert lower>r('9.0025') and upper<r('9.0579') and tail<r('.00016007')
    t=r(.219)
    N=R(0,r(.08)*r(6.35)*tail+r('2e-7'))
    b=R(0,r(.06))
    L=r('.01849597')+r('.000192')*b+r('.08')*t*(r('4.14635629')+r('.04701')*b)
    def test(z):
        w=z+(H-N)/r(.08)
        assert lo(w)>0 and rho-sigma*w>0
        def low(z):
            y=z+(lo(H)-lo(N))/r(.08)
            return lo(H)*lo(rho)+r(.08)*t*z-r(.04)*hi(sigma)*y**2
        lb=lo(low(lo(z))).min(lo(low(hi(z))))
        ub=hi(hi(H)*(hi(rho)-t)+t*hi(N)+r(.04)*t*t/lo(sigma))
        J=lb.union(ub)+V+R(0,r('1e-7'))-L
        show("gain input",lo(w),hi(w),"J",lo(J),hi(J))
        return J
    assert abs(test(alpha))<r('.002')
    assert abs(test(R('3.946').union(r('4.39'))))<r('.00179')
print('PASS both early arms and both trace gains before proving separation')
