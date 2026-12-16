"""Trial-independent disjunction over all legal chain lengths and mean ranges."""
from center import *
from stability import stability
import derivatives as der
import json

import traceback
D=10**6
def solve(n,a,b):
 B=iv(R(a)/D,R(b)/D)
 print('cell',n,a,b,flush=True)
 try:
  S=geo.run(B,n)
  print('gate',min(lo(t) for arm in S for t in arm.d).str(10),max(hi(t) for arm in S for t in arm.l).str(10))
  S=initial(B,n,S)
  force(S);update(S)
  z=V=None
  for i in range(6):
   V=refresh(S,V)
   assert not der.post_launch
   assert len(V)==n+5 and all(m[1]<r('.01') and m[5]>0 for m in V)
   update(S);force(S);update(S)
   z,p,ramp=secant(B,S,5,z)
   force(S);update(S)
   beta=locate(S,V)
  beta=center_test(S,V,p,ramp)
 except Out as err:
  tr=traceback.extract_tb(err.__traceback__)
  u,v=err.args
  assert not u.overlaps(v)
  print('disjoint',n,a,b,[(p.name,p.lineno) for p in tr],rounded([u,v]),flush=True)
  return None,None,None
 stability(beta,S)
 if n==4 and a==-57000 and b==57000:
  probes(S,V,False)
 return rounded(beta),export(S,p,ramp,V),(S,V)

def cover(n,a,b):
 if b-a<=125000:
  beta,data,_=solve(n,a,b)
  # Bisect noncentral transition cells whose fixed points clip this input.
  if (not beta or a<=0<=b or b-a<=32000 or
      (beta[0]<=a*1000 and b*1000<=beta[1])):
   print("ROW",json.dumps([n,a,b,beta,data],separators=(',',':')),flush=True)
   return
  print("split",n,a,b,flush=True)
 t=(a+b)//2
 cover(n,a,t);cover(n,t,b)

def main():
 assert ctx.prec==192
 geo.fixed()
 for n,a,b in [(4,-162000,-57000),(4,-57000,57000),(4,57000,1650000),(3,-12000,3670000)]:
  cover(n,a,b)
 assert not der.post_launch and not der.counts['raised']
 assert report['denominator']>r('.9812') and report['secant']>r('.3717')
 print('moments',report)
 print("counts",der.counts,flush=True)
 print("CLOSED physical rows before 7.25",flush=True)
if __name__=='__main__':main()
