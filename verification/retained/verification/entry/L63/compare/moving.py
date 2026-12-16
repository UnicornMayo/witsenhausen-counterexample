"""Check the moving Legendre constants separately from uniform translation."""
from ranks import *

B=pm(".057")
arm=r(".00031")
maxima=[]
for o,row in zip((1,-1),mu(data["central"])):
    q0,qr,u0,ur,pr,d,kap,L,x,u,m,col,rfree,rswitch,e4upper,alpha,end=row
    D=o*B
    for j in range(5):
        h0=r(a["derivatives"][j][0])
        t=u0[j]-c[j]+(o*ur[j]-h0*s)*D+(pr[3+j] if j else 0)+pm(arm*ab(h0))
        maxima.append(ab(t+m[j][0]))
        show("moving",o,j,maxima[-1])
show("moving maximum",max(hi(t) for t in maxima))
assert max(hi(t) for t in maxima)<r(".149")
print("PASS moving reference constants")
