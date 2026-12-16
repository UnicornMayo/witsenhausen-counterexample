"""Adapted from J69 with the constrained quadratic test.
Direct quadrature for the relative Gaussian refit on both families.
Trial moment propagation adapted from L38. No imported project modules.
"""
from pathlib import Path
import os,json,hashlib
from types import SimpleNamespace
from math import factorial
from flint import arb as R, arb_poly as P, arb_mat as Mat, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=180
root=Path(__file__).parent
Z=R(0);I=R(1); pi=R.pi();half=I/2
def r(x):return R(str(x))
def mag(x):return abs(x).upper()
def pm(x):return R(0,mag(x))
def lo(x):return x.lower()
def hi(x):return x.upper()
def iv(x,y):return x.union(y)
def cap(x,y):return x.intersection(y)
def phi(x):return (-x*x/2).exp()/(2*pi).sqrt()
def Q(x):return (x/R(2).sqrt()).erfc()/2
def tail(x):return Q(x/5)
def density(x):return phi(x/5)/5
def mass(x,y):return tail(x)-tail(y)
def hull(vals):
    vals=list(vals)
    return min(map(lo,vals)).union(max(map(hi,vals)))
def show(tag,*args):
    print(tag,*(x.str(11) if isinstance(x,R) else x for x in args),flush=True)
def source(x,h):
    def corner(l,L):
        m=mass(l,l+L)
        p,q=density(l)/m,density(l+L)/m
        mu=25*(p-q)-l
        return mu,L-mu,p,q
    return list(map(hull,zip(*(corner(l,L) for l in [lo(x),hi(x)] for L in [lo(h),hi(h)]))))
def logratio(x,L,K):
    def val(t,l,k):return (mass(t-l,t)/mass(t,t+k)).log()
    return iv(val(lo(x),lo(L),hi(K)),val(hi(x),hi(L),lo(K)))
def cheb(x,n):
    seq=[P([1]),x]
    for k in range(2,n):seq.append(2*x*seq[-1]-seq[-2])
    return seq
def combine(a,b):return sum(x*y for x,y in zip(a,b))
nine=(root/'basis.json').read_bytes()
assert hashlib.sha256(nine).hexdigest()=='16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9'
nine=json.loads(nine)['coarse']
assert len(nine)==21 and all(len(y)==92 for y in nine)
for j,y in enumerate(nine):
    assert all(y[i]==(-1)**(1+j)*y[9-i] for i in range(10))
    assert j%2==1 or y[-1]==0
    assert all(y[10+9*i+k]==(-1)**(1+j+k)*y[10+9*(8-i)+k] for i in range(9) for k in range(9))
fs=cheb(P([0,I/r('3.8')]),21)
oldT=[combine(fs,line)*r('1e-14') for line in zip(*nine)]
blob=Path(__file__).with_name('trial.json').read_bytes()
assert hashlib.sha256(blob).hexdigest()=='5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67'
data=json.loads(blob)
assert len(data)==6
C=[list(map(R,x['c'])) for x in data]
V=[list(map(R,x['v'])) for x in data]
assert all(x.is_zero() for x in C[0][::2]+V[0][1::2])
assert all(len(c)==19 and len(v)<=19 for c,v in zip(C,V))
right=[P([r(x['r']),r(x['speed'])]) for x in data]
TBL11=[P([-x[0],x[1]]) for x in right[::-1]]+right
def coeff(j):
 i=abs(j-5)
 sign=1 if j>=5 else -1
 return [P([c*sign**(k+1), V[i][k]*sign**k if k<len(V[i]) else Z]) for k,c in enumerate(C[i])]
def legendre():
 t=P([0,1])
 y=[P([1]),t]
 for j in range(2,19):y.append(((2*j-1)*t*y[-1]-(j-1)*y[-2])*(I/j))
 return y

def hmax(x):return hi(abs(x))
def logm(a,h):
 b=hi(a)
 x=lo(a)
 v=hi(h)
 return iv(mass(b,b+lo(h)).min(mass(x,x+lo(h))),mass(x.max(-v/2).min(b),x.max(-v/2).min(b)+v))

def action(bx,j,wide):
 TBL=oldT if wide else TBL11
 H=TBL[j+1]-TBL[j]
 h=H(bx);x=TBL[j](bx)
 vals=oldT[10+9*j:19+9*j] if wide else coeff(j)
 ctr=vals[0];family=vals[1:]
 t=bx.mid()
 old=ctx.prec
 ctx.prec=320 if wide else 720
 basis=cheb(P([0,1]),9) if wide else legendre()
 f=combine(basis[1:],[p(t) for p in family])
 d=sum(hmax(p.derivative()(bx)) for p in family)*bx.rad()
 c=TBL[j](t);z=TBL[j+1](t)
 w=2/(z-c)
 M=mass(c,z)
 v=[M]
 deg=32 if wide else 72
 for i in range(deg):
  v.append(w*(25*((-1)**i*density(c)-density(z)+(i*w*v[-2] if i else 0))-(c+z)*v[-1]/2))
 def avg(g):
  assert g.degree()<=deg
  return combine(v,g.coeffs())/M
 mu=avg(f)
 y=f-mu
 v2=avg(y*y);v3=avg(y**3);v4=avg(y**4)
 ctx.prec=old
 # For normalized affine source coordinate t the log density is -x H t/25 - H^2 t^2/50 + constant.
 sc=(hmax((TBL[j]*H).derivative()(bx))/25+hmax((H**2).derivative()(bx))/50)*bx.rad()
 dm=d+v2.sqrt()*(sc/2).sinh()
 w=mu+pm(hi(dm))
 # centered V uses second raw moment at the base mean (upper); lower by change of norm
 V=iv((v2.sqrt()*(-sc/2).exp()-d)**2,(v2.sqrt()*(sc/2).exp()+d)**2)
 t=d+dm
 f4=hi((v4.sqrt().sqrt()*(sc/4).exp()+t)**4)
 low3=v3+pm((sc.exp()-1)*(v2*v4).sqrt()+3*t*sc.exp()*v2+3*t*t*sc.exp()*v2.sqrt()+t**3)
 f3=cap(low3,pm((hi(V)*f4).sqrt()))
 offs=[sum(((-1)**(i*k))*p(bx) for i,p in enumerate(family,1)) for k in [1,0]]
 assert offs[0]<offs[1] and v2.sqrt()*(-sc/2).exp()>d
 dis=hi(abs(iv(*offs)-w))
 slopes=[p(bx)*2/h for p in family]
 lower=slopes[0]-sum((i*i if wide else i*(i+1)*half)*hmax(x) for i,x in enumerate(slopes[1:],2))
 upper=slopes[0]+sum((i*i if wide else i*(i+1)*half)*hmax(x) for i,x in enumerate(slopes[1:],2))
 return SimpleNamespace(x=x,q=TBL[j],H=H,L=h,m=logm(x,h),V=V,f=f4,m3=f3,h=dis,w=w,ends=offs,c=ctr,lower=lo(lower),upper=hi(upper))

def panels(bx,wide):
 S=[action(bx,j,wide) for j in range(9 if wide else 11)]
 E=[]
 for a,b in zip(S,S[1:]):
  d=(b.c-a.c)(bx)+b.w-a.w
  e=logratio(b.x,a.L,b.L)
  j=(b.c-a.c)(bx)+b.ends[0]-a.ends[1]
  E.append(SimpleNamespace(d=d,l=e,A=a,B=b,jump=j))
 return S,E




# Three tilted moments. Reflect odd orders for the right population.
def coefficients(S,sign):
    H=S.h; m=S.f
    data=[I,Z,S.V,sign*S.m3,Z.union(m),pm(m*H),Z.union(m*H**2)]
    return [[data[k+j]/factorial(k) for k in range(7-j)] for j in range(3)]
def profile(x,S,coef):
    he=[I,x]
    for k in range(1,6):he.append(x*he[-1]-k*he[-2])
    a=mag(x); b=a+S.h
    g,p=I,b
    e=S.f*S.h**3*(a*S.h).exp()
    U=[]
    for k in range(1,7):
        g,p=p,b*p+k*g
        if k>=4:U.append(e*p/factorial(k+1))
    A,D,E=[sum(w*v for w,v in zip(he,c))+pm(t) for c,t in zip(coef,U[::-1])]
    A=A.max((-S.V/2).exp())
    return A,x*A-D,he[2]*A-2*x*D+E,[he[k]**2 for k in (2,3,4)]
step=20; Qerr=r('2e-7')
nodes=[(R(k)/step,(-(R(k)/step)**2/2).exp()) for k in range(-9*step,9*step+1)]
def integrate(e,eta):
    d=e.d; t=e.l/d; a=d/2+t; b=d/2-t
    assert r('1.8')<a<r('5.3') and r('1.8')<b<r('5.3')
    U,V=e.A,e.B
    left=coefficients(U,1);right=coefficients(V,-1)
    m1=m2=energy=Z
    C1=[Z]*3;C2=[Z]*3
    perturb=(I/(1+eta)).union(I/(1-eta))
    for h,normal in nodes:
        A,X,X2,H=profile(a+h,U,left)
        B,Y,Y2,K=profile(b-h,V,right)
        f=(h*d/2).exp(); w=I/f
        beta=w/(f+w); alpha=f/(f+w)
        mix=(beta*A+alpha*B).max(r('-.0025').exp())
        base=normal*(-t*h).exp()/(f+w)/mix
        P=base*(X*Y2+X2*Y)*perturb/(2*mix)
        m1+=P*beta*A; m2+=P*alpha*B
        energy+=base*beta*alpha*((X*B+A*Y)/mix)**2
        for j in range(3):
            C1[j]+=base*B*H[j];C2[j]+=base*A*K[j]
    m1=m1/step+pm(Qerr);m2=m2/step+pm(Qerr)
    assert m1>0 and m2>0
    e.means=[m1,m2]
    e.factors=[phi(a),phi(b)]
    e.energy=hi(energy/step+Qerr)
    def centering(Q,z,gap):
        return [hi(z*(d+gap)**2*(x/step+Qerr)) for x in Q]
    e.C1=centering(C1,phi(a),V.h)
    e.C2=centering(C2,phi(b),U.h)
def centered(S,H):
    co=[(factorial(k)*(k+1)**2+S.h**2*factorial(k+1)+1+h).sqrt() for k,h in enumerate(H,1)]
    root=(S.V*co[0]**2+mag(S.m3)*co[0]*co[1]+S.f*co[1]**2/4).sqrt()
    root+=S.f.sqrt()*S.h*co[2]/6
    root+=S.f.sqrt()*S.h**2*(5+75*R(5).sqrt())/(24*I).sqrt()/r('.84')
    return hi((S.V/2).exp()*root**2)

a=r('.04'); k=r('.03975'); c=r('.60')
def constants(n):
    if n==9:
        eta,u,v,b,goal,pay,keep,fee=map(r,['.014','.007','.010','.022','.969','.010','.016','302'])
    else:
        eta,u,v,b,goal,pay,keep,fee=map(r,['.032','.016','.022','.020','.980','.008','.001','345'])
    rho=1-eta;tau=1+eta; w=r('.0002')
    factor=tau*(1+u+v+w+b)
    C=factor/k
    L=factor*5*a**2/(3*(k+c))
    H=a*r('.029')/tau-C*(a*eta/(2*rho))**2/u
    W=1/rho+factor*r('2.5')*r('.055')/(k+c)/rho**2
    assert 0<H<L and C/(4*b)<fee
    assert 1-eta/3-goal-pay>keep
    return SimpleNamespace(eta=eta,C=C,H=H,L=L,W=W,theta=2*C/v,
        remote=C*r('1e-12')/w+W*r('1e-6'),goal=goal)
def times(x,c):return [c*t for t in x]
def add(x,y,c=I):return [u+c*v for u,v in zip(x,y)]
def rows(S,E,B,g):
    d=len(E);zero=[Z]*d; phase=[]
    eps=[];mu=[];pieces=[]
    for i,s in enumerate(S):
        x,y,h,t=source(s.x,s.L)
        v=zero[:];w=zero[:]
        if i:
            D=(h/(a*E[i-1].jump)).sqrt()
            v[i-1]=-D;w[i-1]=D*x
        if i<d:
            D=(t/(a*E[i].jump)).sqrt()
            v[i]=D;w[i]=D*y
            cut=S[i+1].q(B)
            gap=S[i+1].c-s.c
            phase.append((gap(B) if d==8 else gap[0])*(density(cut)/(a*E[i].jump)).sqrt())
        eps.append(v);mu.append(w)
        # Local Dirichlet estimate. Retain BOTH boundary terms.
        distance=abs(s.x.union(s.x+s.L)).lower().max(Z)
        spectral=lo(r('.06')+pi**2/s.L**2+distance**2/2500)
        b=(g.L-g.H)/spectral
        pieces.extend([(g.remote+b,v),(-g.H-a*b,w)])
        for j,sign in [(i-1,-1),(i,1)]:
            if 0<=j<d:
                z=zero[:];z[j]=I
                pieces.append((sign*b*S[j+1].q(B)/(25*a*E[j].jump),z))
    main=[times(x,a) for x in mu]
    for i,e in enumerate(E):
        left=add(times(eps[i+1],(e.l/2).exp()),eps[i],-I)
        right=add(eps[i+1],eps[i],-(-e.l/2).exp())
        for p,delta in enumerate([left,right]):
            t=times(delta,e.factors[p])
            main[i+p]=add(main[i+p],t,-e.means[p].mid())
            pieces.append((g.theta*e.means[p].rad()**2,t))
        p=int(i>=d//2)
        pieces.append((g.W*e.factors[p]*e.energy,[left,right][p]))
    pieces.extend((g.C,t) for t in main)
    return pieces,phase
def verify_matrix(pieces,phase,goal):
    n=len(phase)
    assert any(x>0 for x in phase)
    A=[[Z]*4 for i in range(n)]
    for cost,v in pieces:
        nz=[(i,t) for i,t in enumerate(v) if not t.is_zero()]
        assert not nz or nz[-1][0]-nz[0][0]<=3
        for i,x in nz:
            for k,y in nz:
                if k<=i:A[i][i-k]-=cost*x*y
    # Lower in Loewner order, retaining the entire interval border.
    debt=[Z]*n
    for i in range(n):
        for k in range(min(4,i+1)):
            el=A[i][k]
            debt[i]+=el.rad()
            if k:debt[i-k]+=el.rad()
            A[i][k]=el.mid()
    for i in range(n):A[i][0]+=goal-debt[i]
    signs=[]; pivots=[]
    v=phase[:]; b=Z
    for i in range(n):
        p=A[i][0]
        assert p>0 or p<0,('band',i,p)
        signs.append(p<0)
        pivots.append(abs(p).lower())
        b-=v[i]**2/p
        for k in range(i+1,min(i+4,n)):
            u=A[k][k-i]/p
            v[k]-=u*v[i]
            for h in range(i+1,k+1):
                A[k][k-h]-=u*A[h][h-i]
    assert b>0 or b<0,('border',n,b,sum(signs))
    signs.append(b<0)
    pivots.append(abs(b).lower())
    return sum(signs)==1,min(pivots)
def compare(n,N,j,g):
    B=(r('3.38') if n==9 else r('.060'))*R(j).union(R(j+1))/N
    S,E=panels(B,n==9)
    for i,s in enumerate(S):
        assert s.lower>r('.029') and 6<s.L<r('8.50') and s.m>0
        assert s.h<r('.24') and 0<s.V<r('.005') and s.ends[1]-s.ends[0]<r('.28')
        assert all(mag(x)<r('.15') for x in s.ends)
        assert all(s.m>p.m or s.m>q.m for p in S[:i] for q in S[i+1:])
    assert (S[-1].c-S[0].c)(B)+r('.56')<75
    margins=[]
    for j,e in enumerate(E):
        assert r('6.5')<e.d<r('8.2') and abs(e.l)<r('9.2') and e.jump>6
        if n==9:assert e.d<r('7.8') and abs(e.l)<r('7.7')
        # Same centers for the full fixed-mass action segment.
        bump=r('.020') if n==11 and j in (0,9) else Z
        D=(e.B.c-e.A.c)(B)+bump
        assert r('6.54')<D<r('8.16')
        budget=D*(r('.625')*D-r('3.8')).min(r('1.16'))
        gap=lo(budget-abs(e.l)-((1+g.eta)/(1-g.eta)).log())
        assert gap>0,(n,B,j,gap)
        margins.append(gap)
        integrate(e,g.eta)
    ratio=(1+g.eta)/(1-g.eta)
    widths=[hi(y.rad()/y.mid()) for e in E for y in e.means]
    lam=[]
    for i,s in enumerate(S):
        F=E[i-1].C2 if i else [Z]*3
        G=E[i].C1 if i<n-1 else [Z]*3
        lam.append(centered(s,[(u+v)*ratio for u,v in zip(F,G)]))
    assert all(x<r('.055') for x in lam)
    pieces,phase=rows(S,E,B,g)
    ok,small=verify_matrix(pieces,phase,g.goal)
    assert ok,(n,N,j)
    return max(widths),max(lam),small,min(margins)
def run(n,N,subset=None):
    g=constants(n)
    show('groups, intervals, target, L,H',n,N,g.goal,g.L,g.H)
    records=[compare(n,N,j,g) for j in (subset if subset is not None else range(N))]
    w,l,p,m=zip(*records)
    show('width, centered, minimum absolute pivot, odds slack',max(w),max(l),min(p),min(m))
    print('PASS signed bordered form, reflected cells',2*len(records),flush=True)

def analytic():
    # Pair quadrature absolute error after removal of the crossing density.
    delta=r('.30'); rho=r('.968')
    assert (delta*(r('8.2')+r('.48'))/2).cos()>r('.25')
    assert r('5.3')+delta+r('.24')<6
    # Envelope constants for mean, energy, and Hermite profiles.
    pref=(delta**2/2+r('.24')*r('5.3')).exp()
    assert pref*16/rho/7**5<70 and pref*4*64/7**6<70
    assert pref*4*r('.0025').exp()<70
    assert 8*I/7<r('1.8')-r('.24')
    integral=70*7**8*(2*pi).sqrt()
    error=2*integral*(1/((2*pi*delta*step).exp()-1)+Q(R(9)))
    assert error<Qerr
    show('per integral error',error)
    # Relative omitted terms, arbitrary number of groups, unimodal masses.
    assert 2**12*(r('9.2')-r('6.26')**2).exp()<r('.001')
    n=2; size=9*n+1
    W=r('1.15')*(r('9.20')-r('6.26')**2).exp()
    count=(n+1)**3
    mean=R(n+1).sqrt()*count*(2/rho+r('1.032')/rho**2)*(size+2)**3*W/r('.999')
    energy=4*(n+1)**5*size**2*W/r('.999')
    center=2*size**2*(r('8.2')+r('4.1'))**8*W/r('.999')
    assert (r('1.032')/rho)**2*r('.005').exp()<r('1.15')
    assert 105<r('1.8')**8 and r('.48')+r('3.60')<r('4.1')
    assert r('.24')*r('1.2')/R(5).sqrt()<r('.16')
    show('remote mean, energy, Hermite',mean,energy,center)
    assert mean<r('1e-6') and energy<r('1e-6') and center<1
def run_all():
    analytic()
    run(9,120)
    run(11,12)
if __name__=='__main__':
    for name in ('ranks.py','basis.json','trial.json'):
        print(name,hashlib.sha256((root/name).read_bytes()).hexdigest())
    run_all()
    print('PASS exact signed constraint, zero corner, interval column')
