"""Raw interval pivots and explicit transfer across both changed outer panels."""
import os,sys
from pathlib import Path
from hashlib import sha256
from flint import arb as A,ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
root=Path(os.environ['SIGNALING_ROOT'])/'proof/strict'
sys.path.insert(0,str(root))
import matrix67 as M
import model67 as model
print('short.py',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
assert sha256((root/'matrix67.py').read_bytes()).hexdigest()=='2cc3f5f9be6ee2905e8192966c636eb5bb1a8843dc8815986047f40dd4d82991'
def inspect(Y,p):
    n=12
    assert len(p)==len(Y)==n and all(p[i].is_zero() if i not in range(2,10) else p[i]>0 for i in range(n))
    K=[[Y[i][j]+p[i]*p[j]/25 for j in range(n)] for i in range(n)]
    ds=[]
    for k in range(n):
        d=K[k][k]
        assert d>A('.065634')
        ds.append(d.lower())
        for i in range(k+1,n):
            for j in range(i,n):
                K[i][j]-=K[k][i]*K[k][j]/d
    print('raw interval pivot lower endpoints',*[v.str(12) for v in ds],flush=True)
    return min(ds)
M.certify=inspect
d,center=M.cell(13,1,0)
print('least pivot',d.str(15),'centered',center.str(15))
print('PASS direct interval pivots')
