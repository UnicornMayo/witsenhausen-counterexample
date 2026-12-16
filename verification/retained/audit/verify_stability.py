"""Read-only audit of the final thirteen-group curvature certificate.

Use this file beside the candidate or pass the candidate's root directory.
See Review.md for scope, inputs and commands.
"""
import contextlib
import io
import os
import sys
import fcntl
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
from flint import arb as A, arb_poly as P, ctx

if not __debug__:
    raise RuntimeError('Use Python without optimization')
here=Path(__file__).resolve().parent
choices=[Path(sys.argv[1]).resolve()] if len(sys.argv)>1 else [
    here.parent/'candidate',here.parent,here.parents[1],Path.cwd()]
root=next(d for d in choices if (d/'verification/methods/Stability.py').is_file())
methods=root/'verification/methods'
for file,digest in [
        ('Stability.py','125ce4db6a5585b067948f97b2df7cb24a3bf16390573f7c9820e8105192916e'),
        ('Uniform.py','9aebf020aaea69f6fb8a60a45a3970b4b21e1e130766a97e41349f9c15bcd5bb'),
        ('Common.py','c79691dd6c0d19fd62a66766570d39ef1fb127a3c23650ed8d6060061c69478e'),
        ('Rows.py','237ada15ea046b8e79cb1e4b03e64f3aa1427f37a10a2a74f5a17af13246ed08'),
        ('../price/strict/matrix67.py','2cc3f5f9be6ee2905e8192966c636eb5bb1a8843dc8815986047f40dd4d82991'),
        ('../price/I67/model67.py','0e465a92086e97be38607c54d7c0ab6d515fa2452722b8a3b7059f99ef7ed156')]:
    assert sha256((methods/file).read_bytes()).hexdigest()==digest,(file,'candidate changed')
    print(file,digest)
# Reuse supervision when supplied. Outside the research workspace the
# ordinary checks/run.py lock gives the same portable fallback as that runner.
if 'WITS_SHARED_SLOT_FD' not in os.environ:
    lock=(root/'checks/run.py').open('rb')
    fcntl.flock(lock,fcntl.LOCK_EX)
    os.environ['WITS_SHARED_SLOT_FD']=str(lock.fileno())
sys.path.insert(0,str(methods))
import Stability as u
data={}
def capture(frame,event,arg):
    if event=='return' and frame.f_code is u.test.__code__:
        data.update(frame.f_locals)
with contextlib.redirect_stdout(io.StringIO()):
    sys.setprofile(capture)
    try:u.test()
    finally:sys.setprofile(None)
ctx.prec=384
one=A(1)
def constants():
    d=A('6.15')
    q=(-d*(d-A('1.55'))).exp()
    assert q*1024<one/1000
    w=A('1.15')*q*1000/999
    m=w*27*A(3).sqrt()*21**3*3
    e=w*4*3**5*19**2
    h=w*2*19**2*A('13.1')**8
    assert (one/200).exp()<A('1.15') and (one/400).exp()<A('1.004')
    assert m<A('7.74e-7') and e<A('2.09e-7') and h<A('.373')
    assert A('.35')*A('1.2')<A('.188')*A(5).sqrt()
    assert (5+90*A(5).sqrt())/(A(24).sqrt()*A('.812'))<52
    assert A('.42')**2/8<A('.025')
    H=A('.35')
    r=H*A('5.85')
    assert (one/400).exp()*(1+(r.exp()-1-r)/(200*H**2))<A('1.195')
    print('remote mean, energy, Hermite',m.str(10),e.str(10),h.str(10))

def integers(x):
    assert x.is_finite()
    scale=2**80
    a=int((x*scale).lower().floor().unique_fmpz())
    b=-int((-x*scale).lower().floor().unique_fmpz())
    return Fraction(a+b,2*scale),Fraction(b-a,2*scale)

def pivots(P):
    M=[[m for m,r in row] for row in P]
    d=len(M)
    for i,row in enumerate(P):
        M[i][i]-=sum(r for m,r in row)
    out=[]
    for i in range(d):
        p=M[i][i]
        out.append(p)
        if p<=0:break
        for j in range(i+1,d):
            for k in range(j,d):
                M[j][k]-=M[i][j]*M[i][k]/p
    return min(out)

def hermite(t,d,H,j):
    # Integrate half-line logistic factors by expanding around z=1/2.
    # Use an even number of terms and 1/(1+r z) in the remainder.
    n=20
    def half(o):
        r=A('1.21')**(-o)
        slope=d.lower()-H if o==-1 else d.upper()+H
        ratio=r/(r+2)
        X=P([t,o])
        he=P([1])
        for k in range(j):he=X*he-o*he.derivative()
        a=(he*he).coeffs()
        def moment(l):
            b=o*t+l*slope
            m=[(A.pi()/2).sqrt()*(b*b/2).exp()*(b/A(2).sqrt()).erfc()]
            m.append(1-b*m[0])
            for i in range(1,len(a)-1):m.append(i*m[i-1]-b*m[i])
            return sum(x*y for x,y in zip(a,m))
        terms=[moment(l) for l in range(n)]
        s=sum(ratio**k*sum(comb(k,l)*(-2)**l*terms[l] for l in range(k+1)) for k in range(n))/(1+r/2)
        return terms[0]-s if o==-1 else s+ratio**n*terms[0]
    return (-t*t/2).exp()/(2*A.pi()).sqrt()*(half(1)+half(-1))

def crossing(left,right):
    d=right.mu-left.mu
    t=(left.n/right.n).log()/d
    return d,d/2+t,d/2-t

def phi(x):
    return (-x*x/2).exp()/(2*A.pi()).sqrt()

def hermite_budget(cells,terms):
    # The first three terms of I67's centered estimate, plus its tail.
    high=[]
    for s,r in zip(cells,terms,strict=True):
        moments=[s.var[0].upper(),abs(s.m3[0]).upper(),s.m4[0].upper()]
        v,m,b=moments
        h=s.H
        x,y,t=[(k+1+f*h*h+extra).sqrt() for k,f,extra in
                zip([4,18,96],[2,6,24],r,strict=True)]
        first=(x*x*v+x*y*m+y*y*b/4).sqrt()
        high.append(((first+b.sqrt()*h*(t/6+56*h))**2*A('1.004')).upper())
    print('independent centered bound',max(high).str(10))
    assert max(high)<A('.080')
    return max(high)

def candidate_charges(cells,edges):
    G=[[A(0)]*3 for s in cells]
    out=[]
    for i,e in enumerate(edges):
        d,x,y=crossing(cells[i],cells[i+1])
        for j,t in enumerate((x,y)):
            endpoint=u.hull(e.u if j==0 else e.v).lower()
            assert t.overlaps(e.u[0] if j==0 else e.v[0])
            for l in range(2,5):
                high=hermite(endpoint,d,cells[i].H+cells[i+1].H,l)
                high*= (d.upper()+cells[i+1-j].H)**2
                assert high<e.L[j][l-2][0].upper(),(i,j,l,high,e.L[j][l-2][0])
                G[i+j][l-2]+=high.upper()
        out.append([e.means[j][0]+A(0,e.sigma[j].upper()) for j in (0,1)]+[e.energy[0].upper()])
    print('72 independent Hermite checks passed')
    assert hermite_budget(cells,G)<A('.068664')
    return out

def matrix(charges,compare=False):
    cells=data['panels']
    edges=data['E']
    cuts=data['cuts']
    orig=data['orig']
    D=12
    a=one/25
    k=A('.039')
    delta=A('1e-6')
    w=A('.0002')
    L=a*a*(one+one/A('1.5'))/(k+A('.6'))
    W=1+A('.080')*(1+A('1.5'))/(k+A('.6'))
    H=delta*W+delta**2*(one+one/w)/k
    r=[]
    T=[]
    V=[]
    F=[]
    for i,s in enumerate(cells):
        x=[A(0)]*D
        y=[A(0)]*D
        if i>0:x[i-1]=(s.fl/(a*edges[i-1].jump)).sqrt()
        if i<D:y[i]=(s.fr/(a*edges[i].jump)).sqrt()
        T.append([q-p for p,q in zip(x,y)])
        V.append([s.dl*p+s.dr*q for p,q in zip(x,y)])
        F.append([a*x for x in V[-1]])
    for i,(m,n,e) in enumerate(charges):
        assert min(m.lower(),n.lower(),e.lower())>0
        d,x1,x2=crossing(cells[i],cells[i+1])
        p,q=[phi(x).sqrt() for x in (x1,x2)]
        y=[q*d2-p*d1 for d1,d2 in zip(T[i],T[i+1])]
        for j,b in enumerate((p*m,q*n)):
            F[i+j]=[s-b*t for s,t in zip(F[i+j],y)]
        r.append((W*e.upper(),y))
    penalty=[A(orig[i+1][0][0]-orig[i][0][0])*(phi(cuts[i+1]/5)/(5*a*e.jump)).sqrt()
             if i not in (0,11) else A(0) for i,e in enumerate(edges)]
    def inner(U,i,j):return sum(row[i]*row[j] for row in U)
    def build(i,j):
        return (A('.975')*int(i==j)+penalty[i]*penalty[j]/100
                -sum(y[i]*y[j]*c for c,y in r)
                -(one+w)/k*inner(F,i,j)-H*inner(T,i,j)
                -L*(25*inner(T,i,j)-inner(V,i,j))/7)
    M=[[build(i,j) for j in range(D)] for i in range(D)]
    if compare:
        assert all(M[i][j].overlaps(data['Y'][min(i,j)][max(i,j)]) for i in range(D) for j in range(D))
    low=pivots([[integers(M[min(i,j)][max(i,j)]) for j in range(D)] for i in range(D)])
    print('least pivot floor in billionths',int(low*10**9))
    return low

if __name__=='__main__':
    constants()
    a=candidate_charges(data['panels'],data['E'])
    assert matrix(a,True)>Fraction('.02919212')
    print('PASS alternative Hermite series and rational matrix elimination')

