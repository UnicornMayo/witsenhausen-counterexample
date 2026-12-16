"""Directed checks for the asymmetric example, the Gaussian application and the opening of Appendix E. Python 3.12, python-flint 0.9.0.
Does not reverify the inherited value or localization theorems.
"""
from flint import arb as A,ctx
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json,sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
ctx.prec=int(sys.argv[1]) if len(sys.argv)>1 else 220
def show(label,*x):
    print(label,*[u.str(14) for u in x])
def row(s):return tuple(map(A,s.split()))
def phi(t):return (-t*t/2).exp()/(2*A.pi()).sqrt()
def gam(t):return phi(t/5)/5
def Q(t):return (t/A(2).sqrt()).erfc()/2
root=Path(__file__).resolve().parent
where=root/'price/I67/data'
def load(name,hexd):
    raw=(where/name).read_bytes()
    assert sha256(raw).hexdigest()==hexd
    assert (root.parent/'checks/proof/I67/data'/name).read_bytes()==raw
    return json.loads(raw)
base=load('base.json','0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41')
motion=load('motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
# Supported, sections 1–2,6. Only the trial data and new deductions are checked.
x=[A(z) for z in base['cuts'][10:12]]
v=[A(z) for z in motion['cuts'][:2]]
levels=[F(p['coefficients'][0]) for p in base['pieces'][7:12]]
assert all(r-l-2*F('.76') > F('5.02')
           for l,r in zip(levels[:-1],levels[1:],strict=True))
assert all(F(base['cuts'][10+i])==-F(base['cuts'][9-i]) for i in range(2))
assert all(1<t<2 for t in v)
a,L,U,Delta,b0,R=row('.04 .16692231009554064768247581 .166922310095540647682618268095951 1.425e-22 4e-8 7.044')
assert U-L<Delta and 5+(U/a).sqrt()<R
assert 2*F('7.044')/(5*F('.04'))==F('70.44')
nu=A('.15237')
assert all(q>t*b0 for q,t in zip(x,v))
deriv=2*sum(gam(q+t*b0)*t for q,t in zip(x,v))
assert deriv>nu
show('Lower bound on the sum of four rank speeds',deriv)
cs=[list(map(F,p['coefficients'])) for p in base['pieces']]
assert all(sum(abs(F(y)) for y in z)<2 for z in motion['cs'][:7])
# The original Legendre panel bound is preserved on each restricted panel.
# At fixed panel coordinate the motion changes actions by at most 2*b0.
assert all(sum(abs(c) for c in z[1:])+2*F('4e-8')<F('.76') for z in cs)
assert all(t[0]>s[0] for s,t in zip(cs[:-1],cs[1:],strict=True))
assert F(base['exterior'][0]['shift'])<levels[0]<levels[4]<F(base['exterior'][1]['shift'])
for i in range(7,11):
    jump=sum((-1)**k*c for k,c in enumerate(cs[i+1]))-sum(cs[i])
    assert jump-4*F('4e-8')>F('6.33')
# The triples, their separation and the slope estimate are from Supported 2.2.
# For the middle four only, check the mass allowance and center positions.
lows=[gam(q+A('.01')) for q in x]
highs=[gam(q-A('.01')) for q in x]
cap=[b0*t*g+A('3e-10') for t,g in zip(v,highs)]
assert all(3*t/g<A('.002') for t,g in zip(cap,lows))
for j in range(2):
    assert A(base['pieces'][9+j]['coefficients'][0])+A('.262') < x[j]
    assert A(base['pieces'][10+j]['coefficients'][0])-A('.262') > x[j]
eps,J,K,speed,lam,B,width=row('6e-13 6.33 4888 1.948 1.08459e-7 70.44 5.02')
# Corollary 6.4 starts at the matched trial. Only the transfer to a
# selected sender also pays the cost of reordering (Supported 2.2).
assert F(1)/F('.00025')==4000 and 10**2*F('.16')==16
KI=4000+16/(A('.08')*a*A('6.12'))
Kperp=B+KI
assert Kperp<K and Kperp*A('8e-13')**2/4>Delta
assert (K*Delta).sqrt()<A('8.346e-10')
assert K+speed**2/lam<A('35003000')
show('Trial and selected sender coefficients, distance to mixture',KI,Kperp,(K*Delta).sqrt())
# Two wings, middle mass at most twice cap.
assert 8*A('.222')*sum(t*t/g for t,g in zip(cap,lows))<eps
assert (K*Delta).sqrt()+eps<J*A('3e-10')
# Sum of charges u^2/B + d^2/K + lam*int b^2 <= Delta.
def bound(x,y,z):
    return (Delta*(B*x*x+K*y*y+z*z/lam)).sqrt()
phase=bound(1/(width*nu),1/(J*nu),1)+eps/(J*nu)
assert phase<A('3.63e-8')<b0
core=bound(1+speed/(width*nu),1+speed/(J*nu),0)+speed*eps/(J*nu)
core_limit,sender_limit,receiver_limit=row('2.547e-9 6.05e-9 9.67e-9')
assert core<core_limit
wide=core_limit+A('3.5e-9')+A('2e-15')
recv=Delta.sqrt()+A('2.28')*core_limit+A('3.8e-9')+2*(11*b0+3*Delta.sqrt())*(sender_limit/2).sqrt()
show('Displacement, core, whole line, report',phase,core,wide,recv)
assert wide<sender_limit and recv<receiver_limit
print('PASS one reading from the action law conditional on inherited estimates')

# Corollary 6.7 for any profile on the same slice costing at most the
# trial. Scalar Sections 2 and 3 give the residual and membership.
assert all(F(base['cuts'][10+i])==-F(base['cuts'][9-i]) for i in range(6))
inner=[A(z) for z in base['cuts'][10:15]]
left=[A(0)]+[q+A('.001') for q in inner]+[A('40.386')]
right=[q-A('.001') for q in inner]+[A('40.359'),A('48.78')]
assert all(Q(l/5)-Q(r/5)>A('1e-16') for l,r in zip(left,right,strict=True))
gap=A('9.054e-28')+A('3.457e-11')*A('3.63e-8')**2
assert gap<A('4.65e-26')
extra=(KI*A('4.65e-26')).sqrt()
assert extra<A('1.50e-11')
assert 1+(A('1.42')**2+2*A('1e16').log()).sqrt()<10
sender=sender_limit+A('1.50e-11')
receiver=receiver_limit+21*A('1.50e-11')
assert sender<A('6.07e-9') and receiver<A('1e-8')
show('Slice residual, action change, whole line, report',gap,extra,sender,receiver)
print('PASS slice recovery from the matched trial and residual')

# Asymmetric example, source concentrations and two endpoint tests.
a,s,m,d,D,r=row('.005 .02 .32 8.98 9 .25')
def bound(z):
    return (A.pi()/2).sqrt()*z*(-z*z/8).exp()
cost=a*s*s+A('.68')*bound(d)+A('.34')*bound(2*d)
rad=(A('.00033')/(a*m)).sqrt()+s
p=A(1152)/10**6
show('Example cost and radius',cost,rad)
assert cost<A('.00033') and rad<A('.48')
assert D+2*rad<10 and d-2*rad>A('8.02') and 2*r<A('8.02')
assert Q(r/2)>A('.45') and A('.45')*r*r>2*p+a*r*(10-r)
x5=A('2.5')
assert 25*phi(x5)*x5/(1+x5**2)>A('.14')>2*p+25*a
assert p+a*r*(10-r)<A(1)/6 and r*r*2<A.pi()**2
shift=A('.48')+r/2+p/(2*a*(A('8.02')-r))
show('Maximum switch deviation',shift)
assert shift<A('.62')
print('PASS asymmetric example')

# Appendix E, recover the lower bound on x I_0 from I_24 > 0.
# Write I_n as a_n I_0 - b_n, using x^2=z.
def curvature(z):
    x=z.sqrt()
    a0,a1,b0,b1=A(1),-x,A(0),A(-1)
    for j in range(1,24):
        a0,a1=a1,j*a0-x*a1
        b0,b1=b1,j*b0-x*b1
    assert a1>0
    return -2+4*x*b1/a1
for z,m in zip(row('1 2 2.5 3'),row('.62 1.031 1.149 1.24'),strict=True):
    lower=curvature(z)
    assert lower>m
    show('Curvature parameter and lower bound',z+1,lower)
assert A('1.031')>A(46)/45 and A('1.50')**2*3<A.pi()**2
r=A('.56')
assert A('.31')*(2-2*r*r/3)*r*r>A('.17')
assert A('.263')*(2-2*r*r/3)>A('.47')
for B,width,h,limit in [row('38.81 8.65 4.65 1.151'),row('47.91 9.50 4.40 1.191')]:
    t=A('.08')*(width+25/B+(h*h+A('.17')/A('.04')).sqrt())
    assert t<limit
    show('Upper force coefficient',t)
assert 1/A('1.8')-4/(A('7.2').exp()-1)>A('.55')
print('PASS curvature, component growth, force and truncated mean')
