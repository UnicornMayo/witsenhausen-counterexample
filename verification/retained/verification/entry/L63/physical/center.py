from verify import *
def center_test(S,V,p,ramp):
 # Original coordinates, indices 3,4,5 for the left, middle and right fixed points.
 A,B=S
 C=profile(S,V)
 def offset(j,excess):
  coeff=deriv(C,j)
  m=C.S[j]
  t=m[0]
  b=sum(coeff[k]*m[k-1] for k in range(2,6))
  b+=P(coeff[6:])(t)*iv(0,hi(m[5]))
  c=r('.08')
  low=lo(c*(1/hi(C.L[j])-1))
  assert low>0
  q=P(coeff[1:])
  v=c*excess+b
  for i in range(5):
   den=q(t)-c
   if hi(den)<low:raise Out(den,low)
   t=cap(t,v/iv(low.max(lo(den)),hi(den)))
  return t
 y=offset(4,B.r[0]-A.g[0])
 z=offset(5,A.c[0]-A.g[1])
 w=offset(3,B.g[1]-B.c[0])
 x=r('7.50')
 beta=cap(A.u[0],iv(-hi(y),4),iv(lo(B.d[0]-w-x),4))
 if A.n==4:beta=cap(beta,iv(-2,hi(x-A.d[0]-z)))
 else:beta=cap(beta,iv(lo(x-A.d[0]-z),hi((B.d[0]-w-y)/2)))
 # Intersect in the common mean before breaking its dependence on the affine spacing projections.
 d1,d2=[arm[0][0] for arm in ramp(Z)]
 f1,f2=[arm[0][0] for arm in ramp(I)]
 dp=f1-d1;dm=f2-d2
 assert 1+dp>0 and 1-dm>0 and 2-dm>0
 ez,ew=p[0][A.n],p[1][B.n]
 pos=(x-z-d1-ez)/(1+dp)
 neg=(d2+ew-w-x)/(1-dm)
 beta=cap(beta,iv(lo(neg),4))
 if A.n==4:beta=cap(beta,iv(-2,hi(pos)))
 else:beta=cap(beta,iv(lo(pos),hi((d2+ew-w-y)/(2-dm))))
 A.u[0]=beta;B.u[0]=-beta
 print("fixed points",rounded([w,y,z]),rounded(beta),flush=True)
 return beta
