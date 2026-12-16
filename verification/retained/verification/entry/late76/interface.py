"""Directed interface checks for one physical law on the full comparison bracket."""
from pathlib import Path
import hashlib,json,os
from center32 import R,n,q,den,Q,phi,hi,lo,show,a,f,p,ctx,H,C,D,L0
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=224
def symmetric(x):
    return R(0,x if isinstance(x,R) else n(x))
def span(x,y):
    return n(x).union(n(y))
def read(box):
    if type(box[0]) is int:
        assert len(box)==2 and box[0]<=box[1]
        return R(box[0]).union(R(box[1]))/10**9
    return list(map(read,box))
def hazard(t):
    return den(t)/q(t)
s=(Path(__file__).with_name('cover62.log')).read_bytes()
assert hashlib.sha256(s).hexdigest()==os.environ['ENTRY_EXPORT_SHA']
lines=s.decode().splitlines()
assert "CLOSED physical rows before 7.25" in lines and any("'raised': 0" in ln for ln in lines)
row,=[json.loads(ln[4:]) for ln in lines if ln.startswith('ROW [4,-57000,57000,')]
probes=[(int(ln.split()[2]),json.loads(ln.split(' ',3)[-1])) for ln in lines if ln.startswith('before separation ')]
assert [o for o,v in probes]==[1,-1] and len(row[4])==2

# Keep beta and the comparison phase error independent. Orient both together.
b=symmetric('.057')
db=symmetric('.00031')
k=n('1.00493')
Q0=n('31.97209689073855')+symmetric('1e-12')
Q1=n('1.237178024180')
z0=n('4.14635629'); z1=n('.04701')
ell0=n('9.02546627'); ell1=n('.46110')
t=n('.219'); c=2*a
assert abs(k*b+db)<n('.060')
Z=span('3.946','4.611')
Lstar=n('.01849597')+c*t*z0+(n('.000192')+c*t*z1)*symmetric('.060')
for (o,probeside),wing in zip(probes,row[4]):
    cut,dc,site,ds,rad,d,mid,ell,x,u,m,cols,free,after,price,z,T=read(wing)
    l=x[3]; mu=u[3]
    assert n('24.10')<l<n('24.25') and n('27.75')<mu<n('27.90')
    assert n('31.66')<T<n('32.52') and n('3.946')<z<n('4.611')
    assert n('-.030')<m[4][0]<n('.24') and m[4][1]<n('.000850')
    assert d[3]-m[3][0]>n('7.3105') and price<n('.079')
    # Hazard is increasing. At the shortest source length use the leftmost start.
    length=lo(d[3]/2-mid[3]+z)
    rate=1/(q(lo(l))/q(lo(l)+length)-1)
    assert rate<n('.00016007')
    # Taylor remainders for log q lie between -shift^2/50 and zero.
    a0=cut[3]; a1=o*dc[3]
    dy=(Q1-z1)
    Y=(site[4]-Q0+z0+rad[7])+(o*ds[4]-k*dy)*b-dy*db
    U=Q1*hazard(Q0)-ell1
    B=(q(a0)/q(Q0)).log()-ell0+(k*U-hazard(a0)*a1)*b+U*db-hazard(a0)*rad[3]
    B+=(-hi(abs(a1*b+rad[3]))**2/50).union(hi(abs(Q1*(k*b+db)))**2/50)
    B-=R(0).union((1+rate).log())
    show('signed bracket',R(o),hi(m[4][1]),rate,lo(Y),hi(Y),lo(B),hi(B))
    assert abs(Y)<n('.00265') and abs(B)<n('.00324')
    H0,rho,sigma,V,E=read(probeside)
    assert n('.21519')<H0<n('.21638') and n('.35830')<rho<n('.36076')
    assert n('.03106')<sigma<n('.03217') and V<n('.00042') and E<n('.079')
    assert sigma.overlaps(cols[4][1])
    assert z+25/lo(T)+n('.079')/(c*lo(z))<n('6.35')
    out=c*n('6.35')*rate+n('2e-7')
    w=z+(H0+symmetric(out))/c
    assert w>0 and rho-sigma*w>0
    # Exact measured-end price P. These are charged only once.
    P=H0*rho+V+symmetric('1e-7')-a*sigma*w*w
    def lower(z):
        return lo(H0)*lo(rho)+lo(V)-n('1e-7')+c*t*z-a*hi(sigma)*(z+(lo(H0)+out)/c)**2-hi(Lstar)
    jm=lower(lo(z)).min(lower(hi(z)))
    jp=hi(H0)*(hi(rho)-t)+t*out+a*t*t/lo(sigma)+hi(V)+n('1e-7')-lo(Lstar)
    show('end price',R(o),lo(P),jm,jp)
    assert lo(P)>n('.00824') and jm>n('-.001912') and jp<n('.001785')

T0=n("31.66");T1=n("32.52");lam=n('1.34')
assert hazard(T1)<lam and 25/T0<n('.79')
assert Q0+Q1*symmetric('.06')<T1
# Log ratio bound follows from the affine bracket, even without the raw projection correlation.
for h in (R(0),lam):
    val=ell0+h*(n('4.15')-z0)+(ell1-h*z1)*symmetric('.06')+symmetric('.00324')+h*symmetric('.00265')
    assert n('8.99')<val<n('9.07')
    show('log M/q(mu+4.15)',h,lo(val),hi(val))
assert n('8.99')-lam*n('.204')>n('8.66')
assert n('9.07')+lam*n('.24')<n('9.392')
assert q(n('24.25'))-q(T0)>n('4e-7')
root=n('27.72')
shift=n('.04330')*25*q(root)/(root*n('4e-7'))
assert shift<n('.001444') and n('4.4')-shift>n('4.39')
coarse=n('.135')*25*q(root)/(root*n('4e-7'))
assert coarse<n('.00451')
show('fourth mean drift',coarse,shift)

# Both refits. Split the prefix and keep the full fourth likelihood as an upper.
w=n('.24'); V=n('.0009'); U=n('6.5')
grow=V*((w*U).exp()-1-w*U)/w**2
assert grow<n('.035')
j=R(14); C0=1/q(T1); k0=j/2-C0.log()/j
assert C0>1 and k0>3 and j-k0>3
remote=j*j*C0*Q(j-k0)+((j-2*k0)**2+4)*Q(k0)+(4*j-4*k0)*phi(k0)
show('common atom growth and remote bound',grow,k0,remote)
assert remote<n('.000024')
s0=n('4.39'); u=n('.79'); d0=n('8.19'); Lx=n('9.392')
assert n('.007')-c*n('.03')*(n('4.611')-s0)>n('.006')
assert n('27.90')+s0<n('32.291') and d0+n('6.90')>14
risk=(d0+n('.03'))**2*((1+grow)*f(d0,Lx)[0]/d0**2+Lx.exp()*Q(U-w)+Q(d0-w))+remote
avail=a*((2*s0-d0)*(d0-2*u)-2*u*u*(-s0/u).exp())
show('fourth atom, available, risk, surplus',avail,risk,avail-risk)
assert avail>n('.155803') and remote<n('.000020230') and risk<n('.140546') and avail-risk>n('.01525')
# First pressure row in center32 is above one. Need no shifted probe.
assert n('.079')+a*s0*s0<1 and n('4.96')-n('.03')>n('4.60')
def sigmoid(x):
    return 1/(1+(-x).exp())
for l,r,Y in [('3.13','4.80','1'),('4.80','5.15','1.17'),('5.15','5.70','1.60')]:
    l,r,Y=map(n,(l,r,Y))
    A=(l-w)*sigmoid(n('8.659')+r*Y-r*r/2)
    assert l>Y and Y*A>1 and Q(Y)*A**2>n('.8939')>n('.850')>n('.079')+a*s0*s0
    show("initial trace",l,r,Y,Q(Y)*A**2)

# Second atom at the observed cut, same harmonic upper, centered full interval.
F,g,G=f(D,L0); Rf=hi(F*(abs(C*g+G)*H).exp())
d=D+C*symmetric(H); L=L0+symmetric(H)
assert d+n('6.90')>14
assert 0<L/d**2<n('.5') and n('.5')-(L-p*(p*L/d**2).tan())/d**2<n('.41')
risk=Rf*(1+n('.41')*grow)+hi(d)**2*hi(L).exp()*Q(U-w)+(hi(d)+n('.03'))**2*Q(lo(d)-w)+remote
cap=V*(((n('7.3')*w).exp()-1)/w+w/2)*(V/2).exp()
show('center atom risk, prefix report cap and tangent',risk,cap,Rf)
assert risk<n('.144941') and cap<n('.018') and Rf<n('.142747')
assert (1-n('.018')/n('5.7'))**2*(-V/2).exp()>n('.993')
assert n('8.66')-V/2>n('8.659')
assert n('.17')-n('.079')>a*n('.19')*n('8.79')
assert n('8.60')-n('3.09')>3 and n('5.70')>3
x3=R(3).sqrt()
c4=12*Q(x3)/(x3*phi(x3))-2
show('fourth differential constant',c4)
assert c4>n('1.24')

# Solve neither scalar sign equation here. Check the input rectangle exactly.
tau=n('70e-6')
assert n('9.392')+tau<n('9.45')
assert n('8.79')+n('.0313')<n('8.83')
assert q(T1)-q(n('38.81'))>n('1e-11')
F=span('-3021','14818')/10**6+symmetric(n('4.32')*tau)
E=span('-3503','9770')/10**6+symmetric(n('1.453')*tau)
assert n('-.009321')<F<n('.019861') and n('-.009858')<E<n('.017297')
assert n('.45')*tau+n('2e-10')<n('.46')*tau+n('1.5e-6')
assert n('.000163')+n('2e-10')<n('.000203') and n('2e-10')<n('.000018')
assert n('.00265')<n('.00386') and n('.00324')<n('.00545')
assert n('.001925')<n('.00200') and n('.0177')>n('.017')
# Optional removal of the lower fifth slope before using the same ordered row.
dl=n('7.31'); du=n('8.83')
assert 25*hazard(T0)-T0<n('.77')
assert n('9.45')/dl**2<n('.5')
u=n('8.66')-p*(p*n('9.45')/dl**2).tan()
assert u>0
kappa=(n('.5')+u/du**2)/(n('.25')-1/du**2)
assert kappa>n('2.46')
lb=n('2.46')*(c*(1-(s0+n('.77'))/dl)-n('.0000337')/dl)/n('1.016')
extra=a*n('.017')*n('.77')**2/lb
show('optional E/F, E lower, energy multiplier change',kappa,lb,extra)
assert lb>n('.056') and extra<n('.0072')
assert 1+F<n('1.016') and 1+E+n('.0072')<n('1.017297')
v=span('27.75','27.90')+n('8.07401227')+n('.09158')*symmetric('.06')+symmetric('.0195')
assert n('35.799')<v<n('36.001') and lo(v)-n('.0313')+n('3.75')>n('39.50')
show('alpha and eta, conditional R lower',1+lo(F),1+hi(F),1+lo(E),1+hi(E),lo(v)-n('.0313')+n('3.75'))
print("PASS preliminary probes, common bracket, true-rank suffix prices, first comparison input")
