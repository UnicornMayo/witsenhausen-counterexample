"""Weighted diagonal dominance on actual secants starting before the first moment lift."""
from joincheck import *
WEIGHTS={
    4:[35,26,28,37,17,14,14,17,51,31,31,39,18,16,15,17],
    3:[81,41,39,59,18,17,375,109,83,104,83,51,30,34]
}
def rowbound(B,S):
    n=S[0].n
    t=WEIGHTS[n]
    mid=B.mid()
    start,slope=predictor(B,S)
    W=direct(B,[x+h*(B-mid) for x,h in zip(start,slope)],S)
    _,_,fp=evaluate(B,W,S,dirn=slope+[I])
    fq=[x for A in S for x in A.f]
    assert all(x>0 for x in fp+fq)
    eta=[iv(2/(hi(x)+hi(y)),1/(lo(x)*lo(y)).sqrt()) for x,y in zip(fp,fq)]
    aux=eta[:n]+[None]*n+eta[n:]+[None]*4
    Y=[[A.d,A.k,A.t,A.ac] for A in S]
    _,A,_=evaluate(B,mix(W,Y,Z,I),S,aux)
    J=grad(A)
    assert len(t)==J.ncols()==J.nrows()==2*n+8
    off=[]; diag=[]
    for i,w in enumerate(t):
        a=lo(J[i,i]*(-1 if i<n or 2*n<=i<2*n+4 else 1))
        assert a>0
        diag.append(a)
        off.append(hi(sum(abs(J[i,k])*v for k,v in enumerate(t) if k!=i)/(w*a)))
    return max(off),min(diag)
