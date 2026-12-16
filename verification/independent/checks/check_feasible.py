"""Independent feasible cost and outer trial moments using Fejer's first rule.
Run with Python 3.12, python-flint 0.9.0 and the extracted certificate directory
as the sole argument. Does not execute any of the certificate's programs.
"""
from flint import arb as A, arb_mat, ctx
from fractions import Fraction as F
from math import comb
from pathlib import Path
import ast, json, sys

if not __debug__:
    raise RuntimeError("Assertions required.")
ctx.prec = 208
root = Path(sys.argv[1])
data = root / "retained/verification/price/I67/data"
base = json.loads((data / "base.json").read_bytes())
motion = json.loads((data / "motion.json").read_bytes())
cuts = [A(x) for x in base["cuts"]]
rows = [[A(c) for c in row["coefficients"]] for row in base["pieces"]]
p = ast.parse((root / "current/checks/Upper.py").read_bytes())
policy = {s.targets[0].id: ast.literal_eval(s.value) for s in p.body
          if isinstance(s, ast.Assign) and s.targets[0].id in ("Q","C","shift")}
assert len(cuts)==20 and len(rows)==19 and all(len(r)==19 for r in rows)
assert len(policy["Q"])==len(policy["C"])==10
assert all(a < b for a,b in zip(cuts,cuts[1:]))
for j in range(20):
    assert F(base["cuts"][j])*10**42 == (1 if j>=10 else -1)*policy["Q"][max(j-10,9-j)]
for i, row in enumerate(base["pieces"]):
    assert row["basis"]=="legendre"
    for j, c in enumerate(row["coefficients"]):
        assert F(c)*10**42 == (1 if i>=9 else (-1)**(j+1))*policy["C"][abs(i-9)][j]
assert not any(policy["C"][0][::2])
for side, tail in zip((-1,1),base["exterior"],strict=True):
    assert F(tail["shift"])*10**42==side*policy["shift"]
# Tail slope overridden by 2e-11 as specified. Thus |A(x)|<=|x|+10 outside.
assert abs(A(policy["shift"])/10**42) < cuts[-1]+10
assert cuts[-2]>69 and sum(map(abs,rows[-1]))<cuts[-2]+10
print("All signed coefficients, cuts and shifts agree exactly.")

# Fejer I rule, exact for degree n-1 by cosine orthogonality at theta_j.
# Integral of T_(2k) = -2/(4k^2-1), odd moments vanish.
n=96
rule=[]
for j in range(n):
    z=A(2*j+1)/(2*n)
    u=z.cos_pi()
    w=(1-2*sum((2*k*z).cos_pi()/(4*k*k-1) for k in range(1,n//2)))*2/n
    assert -1<u<1 and w>0
    rule.append((u,w))
assert sum(w for u,w in rule).contains(2)
normalizer=(2*A.pi()).rsqrt()
def phi(x):
    return normalizer*(-x*x/2).exp()
def Q(x):
    return (x/A(2).sqrt()).erfc()/2
def action(i,u):
    # Binomial form of the Legendre polynomial
    a,b=(u-1)/2,(u+1)/2
    return sum(c*sum(comb(j,k)**2*a**(j-k)*b**k for k in range(j+1))
               for j,c in enumerate(rows[i]))
def atoms(i,upper=None):
    l,r=cuts[i:i+2]
    end=r if upper is None else upper
    assert 0 < end-l < 11
    for t,w in rule:
        x=l+(end-l)*(1+t)/2
        u=t if upper is None else 2*(x-l)/(r-l)-1
        v=action(i,u)
        mass=w*(end-l)*phi(x/5)/10
        assert abs(v)<65 and mass>0
        yield mass,v,x
# On the Bernstein ellipse rho=4, |u|<=17/8, |Im u|<=15/8. On the
# truncated sixth panel the affine map sends this ellipse into itself.
# By recurrence |P_j|<=6^j and by the coefficient checks |A|<67, |Im A|<2.
# |x| < 82 and |Im x| < 11. Therefore |gamma|<1 and |phi(y-A)|<3.
for i in range(1,18):
    assert sum(map(abs,rows[i]))<65
    assert sum(abs(c)*6**j for j,c in enumerate(rows[i]) if j)<2
    assert abs(cuts[i]+cuts[i+1])/2+(cuts[i+1]-cuts[i])*17/16 < 82
assert normalizer*A("2.42").exp()/5<1 and normalizer*A(2).exp()<3
assert A("5.5")*max(149**2/25+67**2,3*(2*65*67+65**2)) < 300000
# Chebyshev truncation at degree n-1 costs <= 2 M rho^-n/(1-1/rho).
# Integral plus positive rule have combined norm 4. M=300000 covers
# zero cost, (2*s*A-s^2)*phi for |s|<=65 and all the moment integrands.
unit_error=A(8*300000)/4**n/(1-A(1)/4)
def enclose(v):
    return v+A(0,unit_error)
t=A('48.78')
moments={}
for i in (14,15):
    cloud=list(atoms(i,t if i==15 else None))
    m,m1,m2=[enclose(sum(w*v**k for w,v,x in cloud)) for k in range(3)]
    assert m.overlaps(Q(cuts[i]/5)-Q((t if i==15 else cuts[i+1])/5))
    mu=m1/m
    var=m2/m-mu**2
    moments[i]=(mu,var.sqrt())
    print("Panel",i,"mass",m.str(26),"mean",mu.str(23),"variance",var.str(20))

for E,lo,hi,T,vmin,vmax in (map(A,s.split()) for s in (
        "1.425e-22 40.3685 40.3748 31.972106 35.89966 35.89985",
        "2e-25 40.37154 40.37179 31.9720972 35.899749 35.899757")):
    B=(E/A('1.08459e-7')).sqrt()
    assert B<A('3.7e-8')
    for i in (13,14,15):
        assert sum(abs(A(x)) for x in motion["cs"][i-9])<A('1.4')
    for i in (14,15):
        assert sum(map(abs,rows[i][1:]))<A('.14')
        vel=abs(A(motion["cuts"][i-10]))
        assert vel < A('1.34')
        l,r=cuts[i]-vel*B,cuts[i]+vel*B
        assert 0 < l < r < (hi if i==15 else T) < t
        jump=action(i,A(-1))-action(i-1,A(1))-A('2.8')*B
        assert jump>7
        Fmax=(E*phi(l/5)/5/(A('.0032')*jump)).sqrt()
        ratios=[(Q(r/5)-Q((T if i==14 else hi)/5))/Fmax]
        if i==15:
            ratios.append((Q(lo/5)-Q(l/5))/Fmax)
        assert all(ratio>1 for ratio in ratios)
        print("Rank margin ratios",i,*(x.str(10) for x in ratios))
    D=49*A('1.34')*B/25
    H=A('1.4')*B+A('.14')*((2*D).exp()-1)
    v,s=moments[14]
    b,sd=moments[15]
    assert A('44.608653')<b-H and b+H<A('44.608655')
    m5,m6=Q(T/5)-Q(lo/5),Q(hi/5)-Q(t/5)
    assert m5>0 and m6>0 and Q(t/5)/m6 < A('2.63e-7')
    e5,e6=[(4000*E/m).sqrt() for m in (m5,m6)]
    assert vmin<v-H-e5 and v+H+e5<vmax
    smin,smax=(-D).exp()*s-A('1.4')*B-e5,D.exp()*s+A('1.4')*B+e5
    assert smin>0 and A('.00046')<smin**2 and smax**2<A('.00048')
    print("Minimum masses",m5.str(14),m6.str(14),"errors",e5.str(14),e6.str(14))
    print("Fifth mean limits",(v-H-e5).str(17),(v+H+e5).str(17))
    print("Fifth variance limits",(smin**2).str(13),(smax**2).str(13))
    if E<A('1e-24'):
        sixth=(D.exp()*sd+A('1.4')*B+e6)**2
        assert sixth<A('.00035')
        print("Sixth variance upper",sixth.str(14))

# Independent observation sum on a half-step lattice. Using the original
# mass, bound maximized gain via the sup over s above, before replacing
# each exact source integral by its Fejer rule. The sampled error is at
# most the sum over 17 panels times the retained y-length, here 160.
cloud=[q for i in range(1,18) for q in atoms(i)]
zero=sum(w*((x-v)**2/25+v*v) for w,v,x in cloud)
rate,width,blocks=760,200,304
assert width*blocks==80*rate
# exp(y*v - v^2/2) factored at y=(width*i+j+.5)/rate.
# Direct exponentials, no recurrence between samples.
right=arb_mat([[(v*(2*j+1)/(2*rate)-v*v/2).exp()*w for j in range(width)]
               for w,v,x in cloud])
left=[[(v*width*i/rate).exp() for w,v,x in cloud] for i in range(blocks)]
p=arb_mat(left)*right
q=arb_mat([[z*v for z,(w,v,x) in zip(row,cloud)] for row in left])*right
gain=A(0)
for i in range(blocks):
    for j in range(width):
        y=A(2*(width*i+j)+1)/(2*rate)
        assert p[i,j]>0
        gain+=phi(y)*q[i,j]**2/p[i,j]
gain*=A(2)/rate
# The strip argument applies to the exact retained prior. A half-step
# offset changes only the phases in Poisson summation. Dropped positive
# and negative lattice tails together <= 2*65^2*Q(80-65-1/rate) since
# |v|<=65. This allows a two-sided enclosure of J_17.
height=A('.023')
assert 65*height < A.pi()/2
strip=2*65**2*(height**2/2).exp()/(65*height).cos()/((2*A.pi()*rate*height).exp()-1)
omitted=2*65**2*Q(15-A(1)/rate)
source=17*161*unit_error
h=cuts[-2]/5
assert (2+A(10)/69)**2/25+(1+A(75)/69)**2<6
tail=300*(h*phi(h)+Q(h))
print("Source, strip, omitted gain, exterior",*(x.str(10) for x in (source,strip,omitted,tail)))
net=zero-gain
print("Net",net.str(48))
lower=net-source-strip-omitted
upper=net+source+strip+tail
U=A('.166922310095540647682618268095951')
assert lower>A('.16692231009554064768261826809594938525667334')
assert upper<A('.16692231009554064768261826809594938525738418')<U
print("Full cost limits",lower.str(48),upper.str(48))
print("Minimum slack to U",(U-upper).str(11))
print("PASS independent feasible endpoint and conditional residual measurements")
