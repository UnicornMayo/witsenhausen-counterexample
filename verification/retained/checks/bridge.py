"""Exact population transfer and alternative diagonal+LDL certificate."""
from pathlib import Path
import sys,os,json
from hashlib import sha256
from fractions import Fraction as Fr
from flint import arb as A, fmpq as Q, fmpq_poly as Poly, ctx
assert __debug__ and "WITS_SHARED_SLOT_FD" in os.environ
path=Path(os.environ['SIGNALING_ROOT'])/'proof/strict'
sys.path.insert(0,str(path))
import matrix67 as M
from model67 import model,base,motion
assert sha256((path/'matrix67.py').read_bytes()).hexdigest()=='2cc3f5f9be6ee2905e8192966c636eb5bb1a8843dc8815986047f40dd4d82991'
print('bridge.py',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
def toQ(s):
    v=Fr(s)
    return Q(v.numerator,v.denominator)
def leg(t,row):
    p=[Q(1),t]
    for j in range(2,19):p.append(((2*j-1)*t*p[-1]-(j-1)*p[-2])/j)
    return sum((x*y for x,y in zip(row,p,strict=True)),Q(0))
X,C=model()
L=[toQ(u) for u in base['cuts']]
T=[];B=[]
for i,panel in enumerate(base['pieces']):
    c=list(map(toQ,panel['coefficients']))
    b=list(map(toQ,motion['cs'][min(abs(i-9),7)]))
    b=b+[Q(0)]*(19-len(b))
    T.append(c);B.append([u*(-1 if i<9 and j%2 else 1) for j,u in enumerate(b)])
for j,x in enumerate(X):
    if j==0 or j==13:assert x==Poly([toQ('48.78')*(1 if j else -1)])
    else:assert x==Poly([L[j+3],toQ(motion['cuts'][max(j-7,6-j)])])
for j,row in enumerate(C):
    i=j+3
    assert all(p.degree()<=1 for p in row)
    assert [p[1] for p in row]==B[i]
    if j not in (0,12):assert [p[0] for p in row]==T[i]
    else:
        for k in range(19):
            u=Q(k-9,9)
            source=((1-u)*X[j][0]+(1+u)*X[j+1][0])/2
            old=(2*source-L[i+1]-L[i])/(L[i+1]-L[i])
            assert leg(old,T[i])==leg(u,[p[0] for p in row])
        assert [p[0] for p in row]!=T[i]
for j in range(1,13):
    for power,coeff in enumerate((T,B)):
        for k,u in ((j,-1),(j-1,1)):
            assert leg(Q(u),[p[power] for p in C[k]])==leg(Q(u),coeff[k+3])
print('PASS affine cuts, all eleven unchanged rows, both 19-point restrictions, both powers at both traces of all twelve cuts.')
assert Fr('44.625023')+Fr('.03854')*(Fr('48.78')-Fr('40.359'))<Fr('44.94957')
assert Fr('.03854')*25/Fr('40.359')<Fr('.0241')
assert Fr('.03866')*25/Fr('31.966')<Fr('.0313')
print('PASS physical table margins')
if os.environ.get('SIGNALING_EXTENDED')=='0':sys.exit(0)
def pivots(m):
    v=[]
    for step in range(len(m)):
        d=m[step][step]
        if not d>0:return v
        v.append(d.lower())
        for i in range(step+1,len(m)):
            for j in range(i,len(m)):
                m[i][j]-=m[step][i]*m[step][j]/d
    return v
prior=M.certify
def inspect(Y,p):
    assert len(Y)==len(p)==12
    assert all(p[i].is_zero() if i not in range(2,10) else p[i]>0 for i in range(12))
    assert prior(Y,p)>=65633
    print('PASS original integer elimination')
    R=range(len(Y))
    A0=[[Y[min(i,j)][max(i,j)]+p[i]*p[j]/25 for j in R] for i in R]
    raw=pivots([row[:] for row in A0])
    assert len(raw)==12 and all(y>A('.065634') for y in raw)
    print('direct interval elimination',len(raw),'of 12 positive')
    mat=[[u.mid() for u in row] for row in A0]
    for i in R:mat[i][i]-=sum(u.rad() for u in A0[i])
    v=pivots(mat)
    print('LDL of row minorant',len(v),*[q.str(11) for q in v])
    assert len(v)==12 and all(y>0 for y in v)
    return min(v)
M.certify=inspect
M.analytic()
d,c=M.cell(13,1,0)
print('PASS alternative elimination, smallest pivot',d.str(14),'centered bound',c.str(14))
