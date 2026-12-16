"""Independent checks of input bounds, with no matrix or posterior calculation."""
from pathlib import Path
from hashlib import sha256
import json
from flint import arb as A, arb_poly as P, ctx

assert __debug__
ctx.prec=960
root=Path(__file__).resolve().parents[1]
def read(name,expected):
    raw=(root/'verification/price/I67/data'/name).read_bytes()
    assert sha256(raw).hexdigest()==expected
    return json.loads(raw)
base=read('base.json','0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41')
motion=read('motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
def g(x): return (-x*x/50).exp()/(5*(2*A.pi()).sqrt())
def q(x): return (x/(5*A(2).sqrt())).erfc()/2
def fmt(*args): print(*(x.str(11) if isinstance(x,A) else x for x in args))
def err(x): return A(0,A(x).upper())
def box(x,y): return A(x).union(A(y))
gap=A('1.43e-22')
phase=A('4e-8')
assert (gap/A('1.08459e-7')).sqrt()<phase
assert g(A(32))>A('1e-10')
assert q(A('31.979'))-q(A('40.359'))>A('7.98e-11')
assert q(A('48.78'))/(q(A('40.386'))-q(A('48.78')))<A('3e-7')
dx=(gap/(A('.006')*A('.04')*A('6.12')*A('1e-10'))).sqrt()*(41*A('.016')/25).exp()+2*phase
err0=(gap/(A('.00025')*A('6.5e-11'))).sqrt()+A('2.2')*phase
fmt('Uniform bounds on physical knots and matched profiles', dx,err0)
assert dx<A('.00003212') and err0<A('.00009390')

def moments(lo,hi,cs):
    # Raw source moments, then Legendre recurrence in the actual source variable.
    m=q(lo)-q(hi)
    M=[A(1)]
    for k in range(1,73):
        boundary=(lo**(k-1)*g(lo)-hi**(k-1)*g(hi))/m
        M.append(25*(boundary+((k-1)*M[-2] if k>1 else 0)))
    z=P([-(lo+hi),2])*(1/(hi-lo))
    shapes=[P([1]),z]
    for k in range(1,18):
        shapes.append(((2*k+1)*z*shapes[-1]-k*shapes[-2])*(A(1)/(k+1)))
    poly=sum(c*v for c,v in zip(cs,shapes,strict=True))
    def avg(p): return sum(c*M[k] for k,c in enumerate(p.coeffs()))
    m=avg(poly)
    return [m]+[avg((poly-m)**k) for k in (2,3,4)]

q0=list(map(A,base['cuts'][3:17]))
q0[0],q0[-1]=A('-48.78'),A('48.78')
v=list(map(A,motion['cuts']))
cs=[list(map(A,row['coefficients'])) for row in base['pieces'][3:16]]
centers=[c[0] for c in cs]
cuts=list(q0)
for j in range(1,13):
    velocity=v[min(abs(j-6),abs(j-7))]
    assert 0<velocity<2
    if j in (1,12):
        cuts[j]=(1 if j==12 else -1)*box('40.359','40.386')
    else:
        assert abs(q0[j])+2*phase<32
        cuts[j]+=err('.001')
assert A('.160')+phase<A('.21')
for i,l,r in [(5,'35.894','35.906'),(6,'44.5947','44.625023')]:
    assert A('.0985')<centers[6+i]-A(r)<centers[6+i]-A(l)<A('.132')
assert max(A('.132')+A('.032'),A('.039')*A('7.88')-A('.0985'))<A('.21')
assert A('.03854')*(A('49.18')-A('40.359'))<A('.34')
assert A('.34')*A('3e-7')<A('1e-6')
assert A('.03854')*max(A(25)/40,A('8.421')-A('.55'))<A('.304')
end=A('.039')/A('1.6')
fmt('End variance and fourth moment upper bounds',end**2,24*end**4)
mass=[]; means=[]; radii=[]; slopes=[]
for i,c in enumerate(cs):
    l,r=cuts[i],cuts[i+1]
    length=r-l
    near=max(A(0),l.lower(),-r.upper())
    assert A(6)<length<A('8.6')
    assert (A.pi()/length)**2+near**2/2500>A('.22')
    n=box(q(l.upper())-q(r.lower()),q(l.lower())-q(r.upper()))
    mass.append(n)
    assert abs(centers[i]+centers[12-i])<A('1e-60')
    if i in (0,12):
        m=(1 if i==12 else -1)*box('44.594699','44.625024')
    else:
        assert n>A('6.5e-11')
        velocities=list(map(A,motion['cs'][abs(i-6)]))
        velocities+=[A(0)]*(len(c)-len(velocities))
        slope=sum((k*(k+1)//2)*(abs(a)+phase*abs(b))
                  for k,(a,b) in enumerate(zip(c,velocities,strict=True)))
        slopes.append(slope)
        assert slope<A('.15') and sum(map(abs,velocities))<2
        mean,v2,v3,v4=moments(q0[i],q0[i+1],c)
        assert v2>0 and v4>0 and v3.is_finite()
        m=mean+err('.001')
        sd=v2.sqrt()+A('.001')
        assert sd**2<A('.005')
        if i>=6: fmt('group',i-6,'zero profile mean and centered moments',mean,v2,v3,v4)
    means.append(m)
    rad=A('.21')+abs(m-centers[i])+2*phase
    assert rad<A('.35')
    radii.append(rad.upper())
fmt('Maximum Legendre derivative bound, maximum centered radius',max(slopes),max(radii))
for i in range(13):
    assert all(mass[i]>l or mass[i]>r for l in mass[:i] for r in mass[i+1:])
    if i==0: continue
    d=means[i]-means[i-1]
    ell=(mass[i-1]/mass[i]).log()
    dc=centers[i]-centers[i-1]+err(4*phase)
    assert dc>A('6.54') and dc-A('.42')>A('6.12')
    assert dc*(dc/2-A('2.8'))>abs(ell)
    assert A('6.5')<d<A('8.8') and abs(ell)<A('1.55')*(d-A('.35'))
    assert all(A('1.8')<w<A('5.85') for w in (d/2+ell/d,d/2-ell/d))
assert centers[-1]-centers[0]+A('.42')+4*phase<90
print('PASS physical inputs and widened hull geometry')
