"""Full-source L1 comparison, starting directly from the rational I67 data.

Use Python with assertions enabled. No proof modules are imported.
"""
from math import comb
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,os
from flint import arb,ctx,fmpq
assert __debug__
if 'WITS_SHARED_SLOT_FD' in os.environ: os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
ctx.prec=280
root=Path(__file__).resolve().parents[1]

def read(name,h):
    v=(root/'verification/price/I67/data'/name).read_bytes()
    assert v==(root/'checks/proof/I67/data'/name).read_bytes()
    assert hashlib.sha256(v).hexdigest()==h
    print(name,h)
    return json.loads(v)

base=read('base.json','0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41')
motion=read('motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
cuts=list(map(F,base['cuts']))
speeds=list(map(F,motion['cuts']))
coeff=[[F(x) for x in t['coefficients']] for t in base['pieces']]
vel=[[F(x) for x in t]+[F(0)]*(19-len(t)) for t in motion['cs']]
assert len(cuts)==20 and len(coeff)==19 and all(len(c)==19 for c in coeff)
assert cuts==[-x for x in cuts[::-1]]
assert all(coeff[9-i][k]==(-1)**(k+1)*coeff[9+i][k] for i in range(10) for k in range(19))
assert all(x==0 for x in vel[0][1::2])
endpoint=F('48.78')
radius=F('4e-8')
assert cuts[15]<endpoint<cuts[16]
X=[-endpoint]+cuts[4:16]+[endpoint]
Z=[F(0)]+speeds[5::-1]+speeds[:6]+[F(0)]
assert len(X)==len(Z)==14 and all(z>0 for z in Z[1:-1])

def raw(x):
    x=F(x)
    return arb(fmpq(x.numerator,x.denominator))
def q(x):
    return (raw(x)/5/arb(2).sqrt()).erfc()/2
def gamma(x):
    return (-raw(x)**2/50).exp()/(5*(2*arb.pi()).sqrt())
def show(name,*xs):
    print(name,*[x.str(14) if isinstance(x,arb) else raw(x).str(14) for x in xs],flush=True)

# Construct Legendre polynomials by the three-term recurrence and project the
# affine restriction back by orthogonality, independently of model67.model.
P=[[F(1)],[F(0),F(1)]]
for j in range(1,18):
    L=[F(0)]+P[-1]
    R=P[-2]+[F(0),F(0)]
    P.append([((2*j+1)*u-j*v)/(j+1) for u,v in zip(L,R)])

def clipped(i,row):
    h=cuts[i+1]-cuts[i]
    scale=(X[i-2]-X[i-3])/h
    offset=(X[i-2]+X[i-3]-cuts[i]-cuts[i+1])/h
    assert 0<scale<1 and abs(offset)+scale==1
    assert offset+scale==1 if i==3 else offset-scale==-1
    a=[sum(x*p[j] for x,p in zip(row,P) if j<len(p)) for j in range(19)]
    b=[sum(a[k]*comb(k,j)*scale**j*offset**(k-j) for k in range(j,19)) for j in range(19)]
    # Half the integral of b(t) t^j over [-1,1].
    m=[sum(t/(j+k+1) for k,t in enumerate(b) if (k+j)%2==0) for j in range(19)]
    result=[(2*j+1)*sum(t*m[k] for k,t in enumerate(poly)) for j,poly in enumerate(P)]
    assert all(b[k]==sum(result[j]*P[j][k] for j in range(k,19)) for k in range(19))
    show('clipping scale, shift',scale,offset)
    return result

C=[clipped(i,coeff[i]) if i in (3,15) else coeff[i] for i in range(3,16)]
V=[[(-1 if i<9 and k%2 else 1)*v for k,v in enumerate(vel[abs(i-9)])] for i in range(3,16)]
assert all(C[6-i][k]==(-1)**(k+1)*C[6+i][k] and V[6-i][k]==(-1)**k*V[6+i][k]
           for k in range(19) for i in range(7))
def trace(i,sign,b):
    return sum((x+b*v)*sign**k for k,(x,v) in enumerate(zip(C[i],V[i])))
assert all(trace(i,s,0)==sum(c*s**k for k,c in enumerate(coeff[i+3]))
           for i,s in [(0,1),(12,-1)])

def terms(B):
    widths=[];bands=[];jumps=[];density=[];gains=[];speed_lower=[]
    smooth=arb(0);motion=arb(0);jump_cost=arb(0)
    for i,(c,v) in enumerate(zip(C,V)):
        lower=X[i+1]-X[i]-B*abs(Z[i+1]-Z[i])
        upper=X[i+1]-X[i]+B*abs(Z[i+1]-Z[i])
        assert lower>F('6.5')
        mass=q(X[i]-B*Z[i])-q(X[i+1]+B*Z[i+1])
        assert mass>0
        sup=[abs(x)+B*abs(y) for x,y in zip(c,v)]
        bands.append(abs(c[0]-coeff[i+3][0])+sum(sup[1:]))
        rest=sum((k*(k+1)//2)*sup[k] for k in range(2,19))
        p=c[1]-B*abs(v[1])-rest
        Pmax=sup[1]+rest
        assert p>0
        widths.append(max(trace(i,1,b)-trace(i,-1,b) for b in (-B,B)))
        u=min(Z[i:i+2]);w=max(Z[i:i+2])
        velmax=sum(map(abs,v))
        velmin=v[0]-sum(map(abs,v[1:]))
        motion+=mass*raw(velmax+2*w*Pmax/lower)
        speed_lower.append(velmin-2*w*Pmax/lower)
        smooth+=mass*raw(velmax-2*u*p/upper)
        if i:
            gamma_max=gamma(abs(X[i])-Z[i]*B)
            assert abs(X[i])>Z[i]*B
            density.append(gamma_max)
            jump=[trace(i,-1,b)-trace(i-1,1,b) for b in (-B,B)]
            jumps+=jump
            gains.append((min(jump),max(jump)))
            jump_cost+=gamma_max*raw(Z[i]*max(jump))
    assert min(speed_lower)>0
    assert min(jumps)>F('6.12') and max(jumps)<9 and sum(density)<raw('.16')
    assert max(bands)<F('.21') and max(widths)<F('.28')
    assert motion<raw('1.046') and jump_cost<raw('.974')
    assert smooth<raw('.97371') and jump_cost<raw('.97320') and smooth+jump_cost<raw('1.947')
    show('max band, max variation, inner five max variation',max(bands),max(widths),max(widths[4:9]))
    show('variations of central to sixth panels',*widths[6:])
    show('min jump, max jump, density sum',min(jumps),max(jumps),sum(density))
    show('absolute smooth estimate, moving jump estimate',motion,jump_cost)
    show('min fixed-source derivative, signed smooth estimate, signed total',min(speed_lower),smooth,smooth+jump_cost)
    face=sum(x*raw((b+s+t)**2/a) for x,(a,b),s,t in zip(density,gains,widths,widths[1:]))
    return smooth+jump_cost,face

speed,face=terms(radius)
upper=F('.166922310095540647682618268095951')
lower=F('.16692231009554064768247581')
budget=F('1.425e-22')
lam=F('1.08459e-7')
assert upper< F('.167') and upper-lower<budget<lam*radius**2
tail=2*(raw('.167')/raw('.04')).sqrt()*(2*q(endpoint)).sqrt()
assert tail<raw('5.4e-11')
def total(s,t):
    return (raw(budget)*(s**2/raw(lam)+4000+t/(raw('.006')*raw('.04')))).sqrt()+tail
gross=total(raw('2.02'),100*raw('.16')/raw('6.12'))
signed=total(raw('1.947'),100*raw('.16')/raw('6.12'))
refined=total(speed,face)
assert gross<raw('7.4e-8') and refined<signed<raw('7.07e-8')
show('phase bound, tail, absolute total, signed total, refined total',(raw(budget)/raw(lam)).sqrt(),tail,gross,signed,refined)
print('PASS raw Legendre restriction, band, derivative, jump, rank weights and total error')
