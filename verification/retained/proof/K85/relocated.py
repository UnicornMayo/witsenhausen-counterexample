"""Independent directed calculation of the first measured-input projection.
All arithmetic decisions use Arb. No earlier numerical code is imported.
"""
import os, json, hashlib, math
from fractions import Fraction as Q
from pathlib import Path
from flint import arb as A, arb_poly as P, ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=288
here=Path(__file__).resolve()
day=here.parents[1]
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
E,kap,al,om,a=map(r,['1e-15','7.078e-8','.001','.00025','.04'])
budget=r('.166922310095540647682618268095951')-r('.1669223100955398')
assert budget<E and E<kap*r('.000119')**2
phase=r('.00012')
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
# Any central rank error <= sqrt(E*.08/(.001*.04*6)).
fmax=(E*r('.08')/(al*a*6)).sqrt()
m0=1-2*q(x[0].lower())-2*fmax
assert m0>r('.48')
def l1(z):return sum(abs(c).upper() for c in z)
tilt=l1(U[0][1:])+R[0]*V[0]*l1(C[0])/25
assert Q(trial[0]['v'][0])==1 and l1(U[0][1:])<r('.000085') and l1(C[0])<r('.118')
betaerr=(E/(om*m0)).sqrt()+tilt*(E/kap).sqrt()
betabound=(E*((1+tilt)**2/kap+1/(om*m0))).sqrt()
assert betaerr<r('.000005') and betabound<r('.000124')
out('budget, middle mass, beta gap, joint beta upper',budget,m0,betaerr,betabound)
# Inner signed balance, with fixed Legendre constant differences.
slope=2*sum(gap[j]*V[j]*bot(x[j]) for j in range(4))
assert 2*gap[0]*V[0]*bot(x[0])>r('.85191')
omit=2*gap[4]*r('.0227')*g(x[4].lower()-r('.0227'))
db=omit/slope
assert omit<r('4.01e-11') and db<r('5e-11') and db+r('.000119')<phase
change=sum((V[j]*top(x[j]))**2*a*jump[j].upper()/bot(x[j]) for j in range(4))
Z=(2*change).sqrt()
# sup log-weight derivative over the tiny span
ld=max((abs(dv[j]).upper()/jump[j].lower()+V[j]*x[j].upper()/25).upper() for j in range(4))
assert Z<r('.68') and (ld*db).exp()<1+r('3e-10')
rank=(E/al).sqrt()*(ld*db/2).exp()+Z*db
assert rank<r('1.00011e-6')
out('balance slope, leakage, phase change, rank derivative, rank norm',slope,omit,db,Z,rank)
for j in range(5):
    left=x[j-1] if j else -x[0]
    width=(x[j]-left).lower()
    # Common-sign endpoint speeds give 0<=dy/db<=vl+vr by quantile calculus.
    assert width>6
    L=V[j-1] if j else V[0]
    speed=2*(L+V[j])/width # convex combination subtracted from nonnegative derivative
    coef=sum(k*(k+1)*(abs(u).upper()+(phase*abs(U[j][k]).upper() if k<len(U[j]) else 0)) for k,u in enumerate(C[j]))/2
    sp=U[j][0]+pm(l1(U[j][1:])+coef*speed)
    assert abs(sp)<4
assert r('1.009')<sp<r('1.376')
out('fourth speed range',sp.lower(),sp.upper())
# Zero-phase fourth mean, directly integrate polynomial times Taylor density.
u,v=R[3:5]; h=(v-u)/2; y=(u+v)/2
w=P([0,1]); base=P([0,-y*h/25,-h*h/50])
def leg(n):
    return sum((math.comb(n,k)**2*(w+1)**k*(w-1)**(n-k) for k in range(n+1)),P([0]))*(r(1)/2**n)
poly=sum((t*leg(k) for k,t in enumerate(C[4])),P([0]))
T=P([1])
for k in range(76,0,-1):T=1+T*base*(r(1)/k)
Rmax=y*h/25+h*h/50
rem=Rmax.exp()*Rmax**77/math.factorial(77)
def integral(p):return sum(2*p[k]/(k+1) for k in range(0,len(p),2))
M=q(u)-q(v)
assert abs(integral(T)*h*g(y)-M)<r('1e-57')
mu=(integral(T*poly)+pm(2*l1(C[4])*rem))*h*g(y)/M
Q4,zeta,ell,dref=map(r,['31.97209689073855','4.14635629','9.02546627','8.07401227'])
b0=(M/q(Q4)).log()-ell; y0=mu-Q4+zeta
assert abs(b0)<r('3e-9') and abs(y0)<r('5e-10')
out('trial mass, fourth mean, log intercept, mean intercept',M,mu,b0,y0)
Aleft=V[3]*iv(bot(x[3]),top(x[3]))
Aright=V[4]*iv(bot(x[4]),top(x[4]))
Ader=Aright-Aleft
assert Ader<0
co2=sum(top(x[j])/(al*a*jump[j].lower()) for j in (3,4))
W2=co2+(Aleft.upper()+Aright.upper())**2/kap
dm=(W2*E).sqrt()
nm=M-dm
assert nm>r('6.6825e-7')
ulog=dm/nm
umean=(E*(4/kap+1/(om*nm))).sqrt()
assert ulog<r('.00228') and umean<r('.00246')
out('trial mass derivative, n floor, log and mean radii',Ader.lower(),Ader.upper(),nm,ulog,umean)
# Supremum of convex support over nonnegative hazard from endpoints.
haz=r('1.31')
assert (r('.00228')**2+(haz*r('.00246'))**2).sqrt()+r('4e-9')<r('.003948')
dlog=Ader/iv(nm,M+dm)
results=[]
for c in (r('0'),haz):
    phasecoef=dlog+c*sp
    norm=(E*(co2/nm**2+c*c/(om*nm)+abs(phasecoef).upper()**2/kap)).sqrt()+abs(b0+c*y0).upper()
    assert norm<r('.003948')
    results.append(norm)
    out('lambda, signed phase endpoints, support',c,phasecoef.lower(),phasecoef.upper(),norm)
envelope=results[1]
assert envelope>results[0]
out('support with exact energy',envelope*(budget/E).sqrt()+r('4e-9'))

# Lift both frozen versions separately. The fourth exit uses the original signs.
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
beta=r('.000124')
assert abs(x[4]-Q4)<r('.000149')
T=x[4]+pm('.0227')
d=dref+pm('.0195')+pm(r('.09158')*phase)
assert abs(T-Q4)<r('.02285') and r('8.054')<d<r('8.094')
L5,H5=map(r,['.0177','.03866'])
assert m(T.lower())<r('.749') and lam(T.upper())<haz
assert H5*25/T.lower()<r('.0313')
# Terminal pressure inputs via direct comparison at mu and the true fifth trace.
Y=iv('-.00183','.00234'); z=zeta+T-Q4-Y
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
for original in ['L63.txt','cover62.txt']:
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
    assert Y.lower()<Yw<Y.upper()
    mw=iv(q(cut.upper())-q(T.lower()),q(cut.lower())-q(T.upper()))
    Bw=(mw/q(Q4)).log()-ell
    Bmin=(b0-ulog).lower()
    assert Bmin>r('-.00229') and Bw<r('.00184')
    elllo=ell+Bmin+(q(Q4)/q(T.lower())).log()
    ellhi=ell+Bw.upper()+(q(Q4)/q(T.upper())).log()+(1+ray).log()
    assert r('8.990')<elllo and ellhi<r('9.061')
    out('wing '+str(i)+' Y and projected log',Yw.lower(),Yw.upper(),Bmin,Bw.upper(),elllo,ellhi)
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
print('PASS first projection and physical input, both orientations')
