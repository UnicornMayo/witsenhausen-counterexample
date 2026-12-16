"""A single mass projection and the two switch tests of Appendix E.5.
Uses the central affine enclosure and the two original prefix records.
The older K85 and translated-corner tests are separate cross-checks.
"""
import os, json, hashlib
from fractions import Fraction as Q
from pathlib import Path
from flint import arb as A, ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=288
here=Path(__file__).resolve()
day=here.parents[1]/'proof'
match=day/'Ordinary-lower/match'
prev=day.parent/'checks/proof/I67/data'
def sha(p):
    print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
for t in (here,match/'trial.json',match/'L63.txt',match/'cover62.txt',prev/'base.json',prev/'motion.json'): sha(t)
def load(p): return json.loads(p.read_bytes())
trial=load(match/'trial.json')
ref,vel=map(load,[prev/'base.json',prev/'motion.json'])
def r(t):return A(str(t))
def iv(u,v):return A(u).union(A(v))
def pm(u):return A(0,A(u))
def q(t):return (t/r(50).sqrt()).erfc()/2
def g(t):return (-t**2/50).exp()/(50*A.pi()).sqrt()
def lam(t):return g(t)/q(t)
def m(t):return 25*lam(t)-t
def out(s,*a):print(s,'  '.join(x.str(13) for x in a))
for i,z in enumerate(trial):
    assert Q(z['r'])==Q(ref['cuts'][10+i])==-Q(ref['cuts'][9-i])
    assert Q(z['speed'])==Q(vel['cuts'][i])
    assert list(map(Q,z['v']))==list(map(Q,vel['cs'][i]))
    for k,a in enumerate(z['c']):
        assert Q(a)==Q(ref['pieces'][9+i]['coefficients'][k])==(-1)**(k+1)*Q(ref['pieces'][9-i]['coefficients'][k])
    if not i:assert all(Q(y)==0 for y in z['v'][1::2])
R=[r(z['r']) for z in trial]; V=[r(z['speed']) for z in trial]
C=[list(map(r,z['c'])) for z in trial]; U=[list(map(r,z['v'])) for z in trial]
E,kap,al,om,a=map(r,['8.1e-16','7.078e-8','.006','.00025','.04'])
budget=r('.166922310095540647682618268095951')-r('.16692231009554017380')+r('3.303e-16')
assert budget<E and E<kap*r('.000107')**2
phase=r('.000107')
x=[x+pm(phase*v) for x,v in zip(R,V)]
def edge(j,sign,co):
    return sum(u*sign**k for k,u in enumerate(co[j]))
dv=[edge(j+1,-1,U)-edge(j,1,U) for j in range(5)]
jump=[edge(j+1,-1,C)-edge(j,1,C)+pm(phase*abs(dv[j]).upper()) for j in range(5)]
gap=[d[0]-c[0] for c,d in zip(C,C[1:])]
assert all(6<t<9 for t in jump)
assert all(0<v<r('1.4') for v in V)
def top(t):return g(t.lower())
def bot(t):return g(t.upper())
assert r('3.29')<x[0] and x[3]<25
# Rank error at a cut from the same energy bound.
fmax=(E*r('.08')/(al*a*6)).sqrt()
m0=1-2*q(x[0].lower())-2*fmax
assert m0>r('.48')
def l1(z):return sum(abs(c).upper() for c in z)
tilt=l1(U[0][1:])+R[0]*V[0]*l1(C[0])/25
assert Q(trial[0]['v'][0])==1 and l1(U[0][1:])<r('.000085') and l1(C[0])<r('.118')
betaerr=(E/(om*m0)).sqrt()+tilt*(E/kap).sqrt()
betabound=(E*((1+tilt)**2/kap+1/(om*m0))).sqrt()
assert betaerr<r('.000005') and betabound<r('.000112')
out('budget, middle mass, beta gap, joint beta upper',budget,m0,betaerr,betabound)

# Only mass needs a comparison with the polynomial family.
assert phase*(1+tilt)+r('2e-6')/r('.48').sqrt()<r('.000112')
assert E < om*r('2e-6')**2
Q4,zeta,ell,dref=map(r,['31.97209689073855','4.14635629','9.02546627','8.07401227'])
M=q(R[3])-q(R[4])
b0=(M/q(Q4)).log()-ell
assert abs(b0)<r('3e-9') and M>r('6.6e-7')
assert min(jump[3:5])>7 and top(x[3])+top(x[4])<r('6.8e-7')
assert V[3]*top(x[3])+V[4]*top(x[4])<r('8e-7')
dm=(E*(r('8e-7')**2/kap+r('6.8e-7')/(al*a*7))).sqrt()
ulog=dm/(r('6.6e-7')-dm)
assert dm<r('5.8e-10') and ulog+r('3e-9')<r('.0009')
out('fourth mass, log intercept, mass error and log bound',M,b0,dm,ulog+r('3e-9'))
def readrow(p):
    lines=p.read_text().splitlines()
    row,=[json.loads(b[4:]) for b in lines if b.startswith('ROW [4,-57000,57000,')]
    probe={int(b.split()[2]):json.loads(b.split(' ',3)[3]) for b in lines if b.startswith('before separation ')}
    return row,probe
def box(x):
    if type(x[0]) is int:
        assert len(x)==2 and x[0]<=x[1]
        return iv(*x)/10**9
    return list(map(box,x))
beta=r('.000112')
haz=r('1.31')
assert abs(x[4]-Q4)<r('.000133')
T=x[4]+pm('.0227')
d=dref+pm('.0195')+pm(r('.09158')*phase)
assert abs(T-Q4)<r('.02285') and r('8.054')<d<r('8.094')
L5,H5=map(r,['.0177','.03866'])
assert m(T.lower())<r('.749') and lam(T.upper())<haz
assert H5*25/T.lower()<r('.0313')
# Terminal pressure inputs via direct comparison at mu and the true fifth trace.
Y=iv('-.00182','.00232'); z=zeta+T-Q4-Y
assert r('4.121')<z<r('4.172')
ngap=L5*(d.lower()-z.upper()-r('.0313'))-r('.0313')
dist=(d.upper()-z.lower())/(1-H5)
assert ngap>r('.036') and dist<r('4.40')
Rlo=Q4-zeta+Y.lower()+d.lower()+ngap+r('3.75')
Rlen=dist+r('4.40')
assert Rlen<r('9.15') and H5*Rlen<r('.354') and Rlo>r('39.50')
N=q(T.upper())-q(Rlo)
ray=q(Rlo)/N
assert N>r('6.5e-11') and ray<r('.000015')
assert m(T.upper())-r('9.15')*ray>r('.747')
Am=H5*25/T.lower()
assert Am**2<r('.000981') and 9*Am**4<r('.000009')
assert Am**3*3<r('.000094') and r('.0313')**3/4<r('.000008')
out('T and d ranges',T.lower(),T.upper(),d.lower(),d.upper())
out('z, n-v lower, R lower, R-T upper',z.lower(),z.upper(),ngap,Rlo,Rlen)
out('N lower, ray, hazard, excess',N,ray,lam(T.upper()),m(T.upper())-r('9.15')*ray,m(T.lower()))
# Ordered independent error bound on the separate fourth risk with its full ray.
h4,V4,t,tau,u=map(r,['.24','.001','.4','.00017','8'])
assert d.lower()-r('.0313')>u and t*(1-t)*u*(u+h4)>1
p=A.pi()
risk=(V4*((V4+h4*h4)/2).exp()+((tau*(V4/2).exp())**(1-t)*(p*t)/(p*t).sin()*(u+h4)*(-t*(1-t)*u**2/2).exp()/(2*p).sqrt()).sqrt())**2
assert risk<r('.000019')
out('separate fourth risk upper',risk)
# In particular use full actual X>T rather than either polynomial completion.
for original in ['L63.txt']:
  print('using',original)
  row,probe=readrow(match/original)
  assert box(row[3]).lower()<-beta and box(row[3]).upper()>beta
  for i,arr in zip((1,-1),box(row[4])):
    out('fourth support endpoints',arr[10][4][0].lower(),arr[10][4][0].upper())
    start,speed,intercept,move,error=arr[:5]
    shape=arr[10]
    for j in range(5):
        assert i*move[j]>0
        diff=intercept[j]-C[j][0]+pm(abs(move[j]).upper()*beta)+(error[3+j] if j else 0)
        assert abs(diff+shape[j][0])<r('.149')
        if j<4:
            assert i*speed[j]>0
            cut=start[j]+pm(abs(speed[j]).upper()*beta)+error[j]
            assert abs(cut-x[j])<r('.003')
    for Hrange,bounds in zip(shape[4], [(-30000,240000),(808,850),(40,48),(0,8)]):
        assert r(bounds[0])<Hrange*10**6<r(bounds[1])
    Yw=intercept[4]+move[4]*pm(beta)+error[7]-Q4+zeta
    assert r('-.00182')<Yw<r('.00232')
    mw=iv(q(cut.upper())-q(T.lower()),q(cut.lower())-q(T.upper()))
    Bw=(mw/q(Q4)).log()-ell
    Bmin=-r('.0009')
    assert Bmin<b0-ulog and b0+ulog<r('.0009')
    elllo=ell+Bmin+(q(Q4)/q(T.lower())).log()
    ellhi=ell+r('.0009')+(q(Q4)/q(T.upper())).log()+(1+ray).log()
    assert r('8.990')<elllo and ellhi<r('9.061')
    out('wing '+str(i)+' Y and projected log',Yw.lower(),Yw.upper(),Bmin,-Bmin,elllo,ellhi)
    H,rho,sigma,old,price=box(probe[i])
    assert price<r('.079') and arr[14]<r('.079') and rho-sigma*(z+(H+r('.00009'))/r('.08'))>0
    tlo=q(T.upper())/mw.upper(); thi=q(T.lower())/mw.lower()
    assert r('.0001')<tlo<thi<tau
    c=r('.08'); Jref=r('.01849597'); k=r('.01752')
    pn=c*tlo*(d.lower()-r('.0313')-z.upper()-r('.749'))-r('2e-7')
    px=c*thi*(z.upper()+r('.749')+r('.079')/(c*z.lower()))+r('2e-7')
    assert 0<pn<px<r('.00009')
    # Concavity in z, endpoint minimum and restricted upper endpoint for maximum.
    def low(zp):
        return H.lower()*rho.lower()-r('1e-7')-Jref-a*sigma.upper()*(zp+H.lower()/c)**2+k*(zp-zeta)
    Jmin=low(z.lower()).min(low(z.upper()))
    zu=z.upper(); arg=zu+(H.upper()-px)/c
    assert k>c*sigma.lower()*arg
    Jmax=H.upper()*rho.upper()+risk+r('1e-7')-Jref+k*(zu-zeta)-a*sigma.lower()*arg**2
    out('wing '+str(i)+' pressure, J',pn,px,Jmin,Jmax)
    assert r('-.00154')<Jmin<Jmax<r('.00129')
print('PASS fourth mass and physical input, both orientations')

# Binary Gaussian integral enclosures as in the L70 calculation.
from math import comb
import os
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=360
def a(x):return A(str(x)) if not isinstance(x,A) else x
def pm(x):return A(0,a(x))
def I(x,y):return a(x).union(a(y))
def lo(x):return a(x).lower()
def hi(x):return a(x).upper()
def mag(x):return hi(abs(a(x)))
def out(name,*v):print(name,*[t.str(10) for x in v for t in (lo(x),hi(x))],flush=True)
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def tail(x):return (x/A(2).sqrt()).erfc()/2
def raw(c,n):
 m=[tail(c)/phi(c)]
 m.append(1-c*m[0])
 for i in range(2,n+1):m.append((i-1)*m[-2]-c*m[-1])
 assert all(x>0 for x in m)
 return m
def half(d,c,n=28):
 # Multiply 1/(1+v) by the interpolation factor 1-((1-v)/2)^n.
 y=[A(0)]*(n+1)
 for j in range(n):
  k=sum(comb(i,j)*2**(n-1-i) for i in range(j,n))*A((-1)**j)/2**n
  y=[x+k*w for x,w in zip(y,raw(c+j*d,n))]
 assert all(x>0 for x in y)
 return [I(lo(x),hi(x)/(1-A(2)**(-n))) for x in y]

def q(x):return tail(x/5)
def hazard(x):return phi(x/5)/(5*q(x))
def m(x):return 25*hazard(x)-x
def binary(d,L):
 c=d/2-L/d
 u=half(d,c)
 w=half(d,d-c)
 z=u[0]+w[0]
 t=(w[1]-u[1])/z
 tt=(w[2]+u[2])/z
 g=L/d
 return d*phi(c)*z*(d**2/4-1-g*g-2*g*t-tt),d*phi(c)*z*(d/2+g+t)
def row(s):return tuple(a(x) for x in s.split())
c,aa,t=a('.08'),a('.04'),a('.01752')
def select(x,i):return lo(x) if i<0 else hi(x)
r,h,V=row('.000015 .354 .001')
t=a('.04')
s=((h*h+4/(t*(1-t))).sqrt()-h)/2
B=(r*(V/2).exp())**(1-t)*A.pi()*t/(A.pi()*t).sin()*(s+h)*phi(A(0))*(-t*(1-t)*s*s/2).exp()
e=(V*((V+h*h)/2).exp()+B.sqrt())**2
out("separate upper",e)
# initially true measured v may be above .092 in error. Use prior Q ext via earlier .0227 and .0195.
Q,Z,D,L=row('31.97209689073855 4.14635629 8.07401227 9.02546627')
l=Q-a('.02285');u=Q+a('.02285')
Rmin=Q-Z-a('.00234')+D-a('.01952')+a('.036')+a('3.75')
N=q(u)-q(Rmin)
r=q(Rmin)/N
out('r rough',r,hazard(u))
ll=L+I('-.0009','.0009')+q(Q).log()-I(q(u),q(l)).log()+I(0,'.000015')
z=Z+pm('.02285')+pm('.00234')
out('measured',z,ll,m(l),m(u))
p=binary(a('8.054'),a('9.061'))[1]*a('1.005')+e+a('1e-9')
out('p initial',p)
d0=a('.03866');C=a('4.40')
# Check the inputs to the translated comparison.


assert a('.08')*(a('8.070')-a('4.16')-a('.8'))-a('.00002')>a('.18')
assert a('.08')*(a('8.070')-a('4.15'))-a('.78')*a('1.005')*a('.095')*a('8.08')/2>a('.012')
assert s>0 and e<a('.000045')
assert a('.0227')+a('.000149')<a('.02285')
assert a('.0195')+a('.09158')*a('.00012')<a('.01952')
assert a('8.054')<D+pm('.01952')<a('8.094')
assert a('.0177')*(a('8.054')-a('4.172')-a('.0313'))-a('.0313')>a('.036')
assert a('6.5e-11')<N and r<a('.000015')
assert a('4.121')<Z+pm('.02285')+pm('.00234')<a('4.172')
assert a('8.990')<ll<a('9.061') and m(l)<a('.749') and m(u)-a('9.15')*a('.000015')>a('.747')
assert a('.03866')*a('9.15')<a('.354')
assert 1+a('.004160')+a('2.1')*r<a('1.005')
assert p<a('.095')
t=a('.01752')
D,Z,L,Q,P=row('8.07401227 4.14635629 9.02546627 31.97209689073855 .01849597')
# Previous estimates include both signs of the displacement, independent of the mean.
X=Q+pm('.028')
U=Q-Z+I('-.00182','.00232')
r,err=row('.000015 2e-10')
B=L+q(Q).log()+I('-.0009','.0009')+I(0,r)
al=1+I(2370,5060)/10**6+pm(hi(a('8')*r))
eta=1+I(1640,4160)/10**6+pm(hi(a('2.1')*r))
rho=pm(hi(a('.45')*r+err))
delta=I(-a('9.15')*r,0)
e=I(0,'.000045')+pm(err)
nu=e-I(aa*a('.0177')*a('.747')**2,hi(aa*a('.03866')*a('.749')**2))-I('-.00154','.00129')
def L5(z):return P-t*(z-Z)
assert mag(X-Q)>a('.02285')+2*a('.00234')

# Use independent adverse endpoints, including the half-line excess.
def test(i,d,b):
 d,b=a(d),a(b)
 z=Z+b
 x=U+z
 l=select(B,i)-q(select(x,i)).log()
 F,E=binary(d,l)
 A,H,R,N,M=[select(y,i) for y in (al,eta,rho,nu,delta)]
 f=c*(d-z-m(select(x,-i))-M)-A*F-R
 G=aa*d*(d-2*z)+H*E+N-L5(z)
 print(i,d.str(8),b.str(8),'D,C,combined log, priced slope',*(u.str(10) for u in (f*10**6,G*10**6,l,c*(d-z)-H*F)),flush=True)

 assert i*f>a('.000008' if i==1 else '.000279') and -i*G>a('.000010' if i==1 else '.000146')
test(-1,'8.0703','-.0042')
test(1,'8.0775','.00456')
z=Z+I('-.0042','.00456')
x=U+z
d=I('8.0703','8.0775')
ll=B-I(q(hi(x)),q(lo(x))).log()
er=eta*I(binary(hi(d),lo(ll))[1],binary(lo(d),hi(ll))[1])+e
out('actual fifth T v d log price',x,U+d,d,ll,er)
assert a('31.966')<x<a('31.979') and mag(x-Q)<a('.006881')
assert a('35.894')<U+d<a('35.906') and a('8.070')<d<a('8.079')
assert a('.087')<er<a('.092')
assert hazard(u)<a('1.31') and mag(x-Q)+a('.000133')<a('.00702')
assert a('.000107')*a('1.237179')+a('1e-12')<a('.000133')
final=a('.0009')+a('1.31')*a('.00688')+a('.000015')
assert final<a('.010') and mag(ll-L)<a('.010')
assert binary(a('8.054'),a('9.061'))[0]<a('.27')
assert a('.08')*(a('8.054')-a('4.172'))-a('.78')*a('1.005')*a('.27')>0
assert a('9.02546627')-a('.010')-a('.000035')>a('9.0149')
assert a('9.02546627')+a('.010')<a('9.0360')
assert a('.0177')*(d-z-a('.0313'))-a('.0313')>a('.037')
assert a('.03866')*(d-z)/(1-a('.03866'))<a('.160')
assert U+d+a('.037')+a('3.75')>a('39.68')
assert d-z+a('.160')+a('4.4')<a('8.50')
assert a('.03866')*a('8.50')<a('.329')
t0=a('31.95')
v0=A(25)/(t0+50/(t0+75/(t0+100/t0)))
assert v0>a('.748') and 25-t0*v0-v0**2<a('.542')
assert a('.542')*a('.03866')**2<a('.000811')
assert d-a('.24')>a('7.80') and d+a('7.51')-a('.23')>a('15.1')
print("PASS mass projection and two direct tests, same full-law inputs")
