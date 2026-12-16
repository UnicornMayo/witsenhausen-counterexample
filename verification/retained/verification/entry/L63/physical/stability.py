"""Positive resolvents for pairs of laws in a common projected enclosure."""
from secants import *
def top(T):return Mat([[hi(abs(T[i,j])) for j in range(T.ncols())] for i in range(T.nrows())])
def err(T):return Mat([[pm(hi(abs(T[i,j]))) for j in range(T.ncols())] for i in range(T.nrows())])
def maxrow(T):
 return max(hi(sum(abs(T[i,j]) for j in range(T.ncols()))) for i in range(T.nrows()))

def stability(beta,S):
 Y=[[A.d,A.k,A.t,A.ac] for A in S]
 aux=[h for A in S for h in ([I/x for x in A.f]+[None]*A.n)]
 assert all(x>0 for A in S for x in A.f)
 _,J,_=evaluate(beta,Y,S,aux)
 A=grad(J)
 N=A.nrows()
 eye=Mat([[int(i==j) for j in range(N)] for i in range(N)])
 pre=Mat([[A[i,j].mid() for j in range(N)] for i in range(N)]).inv()
 C=Mat([[pre[i,j].mid() for j in range(N)] for i in range(N)])
 E=eye-C*A
 B=top(E)
 H=(eye-B).inv()
 w=vector(H*column([I]*N))
 assert all(v>0 for v in w)
 a=max(hi(v) for v in w)
 q=hi(1-1/a)
 assert q<1
 G=H*top(C)
 M=Mat([[o*(int(start<=v<start+i)+(half if v==start+i else Z)+int(v==start+A.n+i)) for v in range(N)]
        for o,start,A in zip([1,-1],(0,2*S[0].n),S) for i in range(A.n)])
 V=M*C+err(top(M*E)*G)
 # Center the inverse derivative in the common-mean direction
 h0=vector(-C*column([J[i,N].mid() for i in range(N)]))
 slope=[x.mid() for x in h0]
 _,d,_=evaluate(beta,Y,S,aux,slope+[I])
 Vb=vector(M*column(slope)-V*d)
 K=span([u+I for u in Vb])
 t=[a for a in (q,maxrow(G),maxrow(V),lo(K),hi(K))]
 print('inverse',*[a.str(7) for a in t],flush=True)
 assert q<r('.105') and maxrow(G)<r('3.15') and maxrow(V)<r('9.70')
 assert K>r('1.003') and K<r('1.183')
 _,U,_=evaluate(beta,Y,S,aux,nuisance=True)
 m=N//2; A=V*U
 def bound(l,h):
  return max(hi(sum(abs(A[i,j]) for j in range(l,h))) for i in range(A.nrows()))
 osc=[bound(0,m),bound(m,2*m),bound(2*m,4*m),bound(4*m,6*m),bound(6*m,7*m+1),bound(7*m+1,7*m+3)]
 assert all(x<r(b) for x,b in zip(osc,['32.64','2.78','.356','6.73','7.61','.00169']))
 print('influence',*[a.str(8) for a in osc],flush=True)
 return t
