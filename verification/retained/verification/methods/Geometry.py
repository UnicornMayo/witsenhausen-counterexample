"""Uniform rank average and local Gaussian row scales on all three trials.
From the root of the project run python3 -B verification/methods/Geometry.py.
This overlays Common.py's final row operation. Original tables play no role.
"""
import sys,os
from pathlib import Path
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parent))
from flint import arb as R,ctx
if "WITS_SHARED_SLOT_FD" not in os.environ:
    import fcntl
    lock = (Path(__file__).resolve().parents[2]/"checks"/"run.py").open("rb")
    fcntl.flock(lock,fcntl.LOCK_EX)
    os.environ["WITS_SHARED_SLOT_FD"]=str(lock.fileno())
import Common as src
import flint
assert __debug__
os.fstat(int(os.environ["WITS_SHARED_SLOT_FD"]))
Z=R(0)
one=R(1)
mu=10**6
def reduce_extrema(x,fn):
    a=x[0]
    for y in x[1:]:a=fn(a,y)
    return a
def source_shape(cuts):
    # Unit-normalized square-root Gaussian density, fixed endpoints have zero cut velocity.
    psi=[Z]+[(-(q**2)/100).exp() for q in cuts]+[Z]
    return [max_abs(a-b,a-c,b-c) for a,b,c in zip(psi,psi[1:],psi[2:])]
def max_abs(*x):
    return reduce_extrema([abs(e) for e in x],R.max)
def rows(M,p):
    n=len(p)
    assert len(q)==n and all(v>=0 for v in p)
    assert all(M[i][j].is_zero() for i in range(n) for j in range(i+4,n))
    # Integrate hats on [i-1/2,i+1/2], in conditional-rank coordinates.
    side=one/8
    center=one-2*side
    t=side/center
    v=[[(j,one if i==j else t) for j in range(max(0,i-1),min(n,i+2))] for i in range(n)]
    P=[sum(w*p[j] for j,w in row) for row in v]
    lam=R('.012')
    def entry(i,j):
        b=sum(w*z*M[min(k,l)][max(k,l)] for k,w in v[i] for l,z in v[j])
        return b+lam*P[i]*P[j]
    A=[[entry(i,j) for j in range(n)] for i in range(n)]
    def floor(x):
        return int((x*mu).lower().floor().unique_fmpz())
    # Certified comparison matrix in integer millionths.
    C=[[floor(e if i==j else -abs(e)) for j,e in enumerate(row)] for i,row in enumerate(A)]
    assert all(row[i]>0 for i,row in enumerate(C))
    def test(s):
        return [(row[i]-sum(abs(e)*s[j] for j,e in enumerate(row) if i!=j)/s[i]).lower() for i,row in enumerate(A)]
    osc=source_shape(q)
    s=[(w*w+t*t).sqrt() for w in osc]
    return C,test(s)
geometry0=src.geometry
def geometry(n,B,X,C,ratio):
    global q
    xs,S,E=geometry0(n,B,X,C,ratio)
    q=[panel.src.x for panel in S[1:]]
    return xs,S,E

def integer_scales(boxes):
    n=len(boxes[0])
    s=[1]*n
    it=0
    while True:
        h=[1+max(sum(-r[i][j]*s[j] for j in range(n) if i!=j)//r[i][i] for r in boxes) for i in range(n)]
        if h==s:break
        assert all(x<=y for x,y in zip(s,h)) and it<1000
        s=h
        it+=1
    gaps=[min(F(sum(r[i][j]*s[j] for j in range(n)),s[i]*mu) for r in boxes) for i in range(n)]
    assert min(gaps)>0
    return s,it,min(gaps)

def main():
    print('Python',sys.version.split()[0],'python-flint',flint.__version__,flush=True)
    src.I.analytic()
    ctx.prec=640
    families=src.families()
    src.margins=rows
    src.geometry=geometry
    for n,N,end in [(13,1,'.000247'),(11,12,'.060'),(9,120,'3.38')]:
        opts=('.014','.007','.010','.022') if n==9 else ('.032','.016','.022','.020')
        vals=[]
        for j in range(N):
            B=src.span(j,j+1)*R(end)/N
            vals.append(src.cell(n,B,families[n],*opts))
        boxes=[v[0][0] for v in vals]
        center=max(v[1] for v in vals)
        assert center<R('.055')
        r0=min(v[2].lower() for v in vals)
        m=list(map(min,zip(*(v[0][1] for v in vals),strict=True)))
        print('groups, cells, maximum centered',n,N,center.str(11),flush=True)
        print('oscillation row minima in millionths',*[int((d*mu).lower().floor().unique_fmpz()) for d in m],flush=True)
        s,it,minimum=integer_scales(boxes)
        print('integer scales',*s,'strict changes',it,'minimum',minimum,flush=True)
        assert minimum>0 and min(m)>0
        assert r0>R('.006')
        print('rank before any row bonus',r0.str(11),flush=True)
    print('PASS all 133 closed cells, both weight rules, retained ten-cut alignment',flush=True)
if __name__=='__main__':main()
