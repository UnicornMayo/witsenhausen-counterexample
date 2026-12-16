"""Two Gaussian signals. Use the same reciprocal as the ordered path.

The price has weights exp(L), 1 at signals 0,d. Split at the equal
likelihood point and enclose each unsigned half moment separately.
"""
from flint import arb as A
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'checks'))
from binary_overlap import coef, den, tail

def phi(x):
    return (-x*x/2).exp()/(2*A.pi()).sqrt()

def raw(x):
    h = tail(x)/phi(x)
    return h, 1-x*h, (1+x*x)*h-x

def half(x,d):
    v = [A(0)]*3
    for k,c in enumerate(coef):
        v = [s+c*r for s,r in zip(v,raw(x+k*d))]
    assert all(s>0 for s in v)
    return [(s/den).union(s/(den-2)) for s in v]

def moments(d,L):
    assert d>0
    x = d/2-L/d
    left,right = half(x,d),half(d-x,d)
    J,K,H = [r+(-1)**k*l for k,(l,r) in enumerate(zip(left,right))]
    f = d*d*phi(x)*J
    m = L+d*K/J
    M = L*L+d*(2*L*K+d*H)/J
    return f,1/d-d/4+M/d**3,A(1)/2-m/d**2,m,M

def binrisk(d,L):
    """Price and partial derivatives of its logarithm."""
    return moments(d,L)[:3]

def binary(d,L,full=False):
    """Force and price on the second signal."""
    f,gd,gl = binrisk(d,L)
    F,E = -f*gd,f*(1-gl)
    return (f,F,E) if full else (F,E)

def power_half(x,d,p):
    """Enclose all half moments with just orders 0,1,2 from the reciprocal."""
    assert d>0 and x>0
    def extend(M,z,n):
        q=(M[0]-M[2])/M[1]
        def U(j): return ((q*q+4*j).sqrt()-q)/2
        for j in range(len(M),n+1):
            lo=M[-1].lower()*j/(z+U(j+1))
            M.append(lo.union(M[-1].upper()*U(j)))
    W=half(x,d)
    if p<=2: return W[:p+1]
    # The smaller complement has density with rate x+d.
    I=list(raw(x))
    J=[v-w for v,w in zip(I,W)]
    assert all(v>0 for v in J)
    extend(J,x+d,min(6,p))
    for j in range(3,len(J)):
        I.append((j-1)*I[-2]-x*I[-1])
        W.append(I[-1]-J[j])
    extend(W,x,p)
    assert len(W)==p+1 and all(v>0 for v in W)
    return W
