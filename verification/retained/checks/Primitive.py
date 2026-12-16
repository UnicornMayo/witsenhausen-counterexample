"""Trial slopes, contact probes, and the primitive on the central nine panels."""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import json
from flint import arb as A, ctx, fmpq as Q

if not __debug__: raise RuntimeError("assertions required")
ctx.prec = 260
root = Path(__file__).resolve().parents[1]

def read(name, digest):
    data = (root/"checks/proof/I67/data"/name).read_bytes()
    assert data == (root/"verification/price/I67/data"/name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return json.loads(data)

def rat(s):
    r = Fraction(s)
    return Q(r.numerator, r.denominator)

base = read("base.json", "0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41")
motion = read("motion.json", "b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc")
q = list(map(rat, base["cuts"]))
v = list(map(rat, motion["cuts"]))
C = [list(map(rat, p["coefficients"])) for p in base["pieces"]]
V = [list(map(rat, row)) + [Q(0)]*(19-len(row)) for row in motion["cs"]]
assert q == [-z for z in q[::-1]] and all(z == 0 for z in V[0][1::2])
assert all(C[9-i][k] == (-1)**(k+1)*C[9+i][k] for k in range(19) for i in range(5))

def gamma(x): return (-A(x)**2/50).exp()/(50*A.pi()).sqrt()
def mass(l,r): return ((A(r)/A(50).sqrt()).erf()-(A(l)/A(50).sqrt()).erf())/2

eps = rat("4e-8")
start = value = Q(0)
energy = A(0)
for i in range(5):
    l, r = q[9+i:11+i]
    u, w = v[max(i-1,0)], v[i]
    c, z = C[9+i], V[i]
    m = c[0]
    assert len(c) == len(z) == 19 and 0 < u < 2 and 0 < w < 2
    assert l + eps*u < m-1 < m+1 < r - eps*w
    res = sum((abs(c[k])+eps*abs(z[k]))*(k*(k+1)//2) for k in range(2,19))
    assert c[1]-eps*abs(z[1])-res > 0
    slope = 2*(c[1]+eps*abs(z[1])+res)/(r-l-eps*abs(w-u))
    assert slope < rat(".035625") < rat(".04")
    assert sum(map(abs,z))+slope*max(u,w) < 2
    if i:
        jump = sum((-1)**k*b for k,b in enumerate(c))-sum(C[8+i])
        err = eps*(sum(map(abs,z))+sum(map(abs,V[i-1])))
        assert 6 < jump-err and jump+err < 9
    # Affine projection preserves each panel mean. The integrated remainder
    # is bounded by the standard deviation times half the panel length.
    tail = sum(map(abs,c[2:]))
    defect = abs(c[1]*(2*m-l-r)/(r-l))+tail+2*eps
    assert defect < rat(".01")
    error = (r-l)*rat(".45")*tail
    if i == 0: center_error = error
    assert error + center_error < rat(".007")
    h = c[1]/(r-l)
    u2, u1 = 1-2*h, 2*(h*(l+r)-m)
    u0 = value-start*(u1+u2*start)
    def P(x): return u0+x*(u1+u2*x)
    start, value = r, P(r)
    print("panel, m, defect, slope, primitive, error",i,
          *(A(z0).str(14) for z0 in (m,defect,slope,P(m),error+center_error)))
    assert P(m) < rat("1.118")
    if i <= 1:
        a = max(l,0)
        M0 = mass(a,r)
        M1 = 25*(gamma(a)-gamma(r))
        M2 = 25*(M0+a*gamma(a)-r*gamma(r))
        energy += 2*(u0*M0+u1*M1+u2*M2)
print("quadratic primitive integral", energy.str(16))
assert A("3.34") < energy
assert rat("1.118")+rat(".007") < rat("1.13")
assert rat("3.34")-rat(".007") > rat("3.30")
assert q[10]-2*eps > 0 and q[14]-2*eps > rat("27.92")
assert max(abs(c[0]) for c in C[5:14]) < rat("27.92")
assert all(rat("6.56") < c[0]-p[0] < rat("7.54") for p,c in zip(C[5:13],C[6:14]))
assert rat("9.96361") < q[11] < rat("9.96362")
assert gamma(q[11]) > A(".01") and mass(-q[11],q[11]) > A(".95")
assert gamma(rat("27.92")) > A("1.35e-8") and gamma(rat("28.92")) > A("4.3e-9")
assert mass(rat("27.92"),rat("28.92")) > A("8e-9")
assert eps*(2*rat("27.92")+4*9*2) < rat(".0001")
print("PASS nine panels, moving trial, primitive")
