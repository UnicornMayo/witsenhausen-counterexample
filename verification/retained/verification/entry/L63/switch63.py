"""One fixed pair and no phase subdivisions. Conditional on the listed physical boxes."""
from math import comb
from os import environ
from flint import arb as R, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=196
def values(t): return tuple(R(s) for s in t.split())
def I(x,y): return R(x).union(R(y))
def pm(x): return I(-R(x),R(x))
def phi(x): return (-x*x/2).exp()/(2*R.pi()).sqrt()
def Q(x): return (x/R(2).sqrt()).erfc()/2
def q(x): return Q(x/5)
def hazard(x): return phi(x/5)/(5*q(x))
def excess(x): return 25*hazard(x)-x
def show(name,*z): print(name, *[(v.lower().str(10),v.upper().str(10)) for v in z])

a,c,t,tau,Y,U,x,y=values('.04 .08 .01752 .000070 .00265 .00324 .0165 .0179')
b=pm('.060')
q0=R('31.97209689073855')+pm('1e-12')
q1,z0,z1,L0,L1,d0,d1,P0,P1=values('1.237178024180 4.14635629 .04701 9.02546627 .46110 8.07401227 .09158 .01849597 .000192')
tlo,thi,dl,dh=values('31.66 32.52 7.2 8.9')
# Independently check auxiliary masses and centered moments. The relative suffix
# is worst at maximal z, minimal mu since q(mu+11.06)/q(mu+4.39) decreases.
# q decreases. Minimize the fourth mass using the upper incoming
# source cut and the LOWER outgoing source cut. Strictly before the switch.
fourth=q(R('24.25'))-q(tlo)
assert fourth>R('4e-7')
assert R('8.99').exp()*q(R('32.05'))>R('4e-7')
show('fourth mass lower and independent log lower',fourth,R('8.99').exp()*q(R('32.05')))
assert q(R('38.81'))/(q(R('32.14'))-q(R('38.81')))<tau
assert R('.03866')**2*(25/tlo)**2<R('.000981')
assert R('.08')*(R('4.40')+25/R('38.81'))+R('.17')/R('3.75')<R('.45')
assert R('.03866')*R('9.15')<R('.354')
for h,w,v,r1,r2,r4 in [('.030','.24','.0009',7,216,52),('.0313','.354','.001',8,354,126)]:
    assert R(h)**3/4<R(r1)/10**6
    assert int(w[1:].ljust(3,'0'))*int(v[1:].ljust(4,'0')) == 10*r2
    assert R(w)**2*R(v)<R(r4)/10**6
# Actual K to L transfer.
assert R('7.31')>dl and R('8.79')+R('.0313')<R('8.83')<dh
assert R('.03866')*25/tlo<R('.0313')
assert 2775+731+375==3881 and 2775+439==3214
assert q(thi)-q(R('38.81'))>R('1e-11')
assert R('8.99')-R('1.34')*R('.204')>R('8.66')
assert R('9.07')+R('1.34')*R('.24')+tau<R('9.45')
assert I(-3021,14818)/10**6+pm(R('4.32')*tau)+1>I('.9966','.9966')
assert I(-3021,14818)/10**6+pm(R('4.32')*tau)+1<R('1.0152')
assert R('.9963')<I(-3503,9770)/10**6+pm(R('1.453')*tau)+1<R('1.0099')
assert R('-.00030')<pm(R('.45')*tau+R('2e-10'))+c*I(-R('9.15')*tau,0)+pm(c*Y)<R('.00025')
gain=2*a*R('.03866')*R('.77')**2
assert R('-.0057')<I(0,'.000163')+pm('2e-10')+pm('.00195')-I(0,gain)+pm((c*dh-t)*Y)<R('.0040')
# Box and derivative signs.
A0,A1,V0,V1=values('.9966 1.0152 .9963 1.0099')
assert hazard(tlo)>R('1.28') and hazard(thi)<R('1.34')
assert 1/(25*hazard(tlo)**2)<R('.025')
assert R('.72')<excess(thi) and excess(tlo)<R('.77')
T=I(tlo,thi)
qq=q0+q1*b
assert tlo<qq+pm(x)<thi
zz=T-q0+z0+(z1-q1)*b
M=I('.72','.77')
LL=L0+L1*b+I('1.28','1.34')*(T-qq)+pm(U)+I(0,tau)
assert R('3.73')<zz<R('4.80') and R('8.2')<LL<10 and dl**2/5>10
pi=R.pi()
ar=R(1)/49
uu=R('.04')+pi*pi*ar**2
star=R('.25')-ar-uu
assert star>R('.185') and uu+4*pi*pi*ar**2<R('.25')
assert R('.25')-(ar/2+(R('.25')+ar)*uu)/star>R('.13')
assert R('.5')-R('.2')*(R('.25')+ar)/star>R('.20')
assert (1+2*ar/star)*ar<R('.025')
assert R('.95')<I(V0,V1)/I(A0,A1)<R('1.05')
assert R('1.34')*dh<12 and R('.72')/dh>R(1)/16 and R('.77')/dl<R(1)/8
assert R('.00030')<R('.01')*c*dl and c*dl/10>t
v=1-(zz+M+I('-.00030','.00025')/c)/I(dl,dh)
assert R('.16')<v<R('.75')
for u in (R(0),R('.75')):
    det=(1+R('6.37')*u)*(R('.90')-R('.315')*u)-(1+6*u)*(R('.135')+R('.525')*u)
    assert det>R('.76')
# Face signs from Jensen and the undamped integral, no pair evaluations here.
left=(pi/2).sqrt()*(-(dl/2-R('8.2')/dl)**2/2-pi**2/(2*dl**2)).exp()*R('.185')*dl**2
right=(pi/2).sqrt()*(5-dh**2/8).exp()*dh**2/4
Hlo=c*(dl-zz-M)-A0*left+R('.00030')
Hhi=c*(dh-zz-M)-A1*right-R('.00025')
assert Hlo<R("-.309") and Hhi>R(".081")
show('H left upper, right lower',Hlo,Hhi)
# One pair evaluation at (d0,L0).  (2/3) sum_{j=0}^{n-1} ((1-2z)/3)^j.
n=18
wts=[R(2*(-2)**k*sum(comb(j,k)*3**(n-1-j) for j in range(k,n)))/3**n for k in range(n)]
def half(p):
    sums=[R(0),R(0),R(0)]
    for k,vv in enumerate(wts):
        xx=p+k*d0
        m=Q(xx)/phi(xx)
        s=1-xx*m
        for j,val in enumerate([m,s,m-xx*s]): sums[j]+=vv*val
    assert all(vv>0 for vv in sums)
    return [vv/(1+pm(R(1)/3**n)) for vv in sums]
w=L0/d0
p=d0/2-w
minus,plus=half(p),half(d0-p)
j,k,h=[d0*phi(p)*(((-1)**i)*minus[i]+plus[i]) for i in range(3)]
F=(d0*d0/4-1-w*w)*j-2*w*k-h
E=(d0/2+w)*j+k
assert F>0 and E>0
show('single pair F E',F,E)
# Ratio bounds on the convex hull of both vertex paths and the anchor.
dlow,dhigh,llow,lhigh=values('8.049 8.100 8.96 9.09')
Zeta=I('1.28','1.34')*x+U+I(0,tau)
assert dlow<d0+d1*b+pm(y)<dhigh
assert llow<L0+L1*b+pm(Zeta.upper())<lhigh
r1=(llow-pi*(pi*lhigh/dlow**2).tan())/dhigh
r2=(lhigh**2+pi*pi)/dlow**2
r31=(lhigh**2+3*pi*pi)/dlow**2
r42=(lhigh**2+5*pi*pi)/dlow**2
Dlo=dlow**2/4-1-r2
Dhi=dhigh**2/4-1-r1**2
assert r1>0 and Dlo>0 and 2*r2<dlow**2/4+1
Klo=dlow/4-(dhigh**2/2+(dhigh**2/4+1-r2)*r2)/(dlow*Dlo)
Khi=dhigh/4-(dlow**2/2+(dlow**2/4+1-r42)*r1**2)/(dhigh*Dhi)
Plo=R('.5')-(lhigh/dlow)*(dhigh**2/4+1)/(dlow*Dlo)
Phi=R('.5')-r1*(dlow**2/4+1-r31)/(dhigh*Dhi)
K=I(Klo,Khi)
P=I(Plo,Phi)
assert R('1.50')<K<R('1.645') and R('.322')<P<R('.381')
d=I(dlow,dhigh)
ratio=(1+2/I(Dlo,Dhi))/d
show('K P E_ell/F',K,P,ratio)
m0=excess(q0)
mp=I('-.025',0)
for s in (-1,1):
    alpha,eta,rho,de=(A0,V0,R('-.00030'),R('-.0057')) if s<0 else (A1,V1,R('.00025'),R('.0040'))
    w0=-K*y+P*Zeta
    w1=-K*d1+P*L1
    ww=s*w0+b*w1
    fs=F*(I(0,1)*ww).exp()
    assert fs>0 and fs<R('.27')
    er=I(0,(abs(ww).exp()*ww**2/2).upper())
    H=c*(d0-z0-m0+s*(y-x-mp*x))-alpha*F*(1+s*w0)-rho
    H+=b*(c*(d1-z1-mp*q1)-alpha*F*w1)-alpha*F*er
    epath=E+fs*(s*((P-1)*y+ratio*Zeta)+b*((P-1)*d1+ratio*L1))
    G=a*(d0+s*y+b*d1)*(d0-2*z0+s*(y-2*x)+b*(d1-2*z1))
    G+=eta*epath-P0-P1*b+s*t*x+de
    show('signed vertex '+str(s)+' H,-G',s*H,-s*G)
    l1,l2=(2042,748) if s<0 else (950,1092)
    assert s*H>R(l1)/10**6 and -s*G>R(l2)/10**6
assert dlow>8 and z0+z1*b+pm(x)<R('4.20')
assert c*(8-R('4.20'))>R('.8')*V1*R('.27')
print('PASS one-anchor implicit switch, conditional on measured and fifth-pair inputs')
