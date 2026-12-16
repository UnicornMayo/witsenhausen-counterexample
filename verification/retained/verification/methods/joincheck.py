"""Two directed tests independent of the signed phase comparison."""
import os,sys
from pathlib import Path
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
from signed import polys
E=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(E/'verification/entry/L63/physical'))
from solve import *
def bounds(x,a,b):
 assert r(a)<x<r(b),(x,a,b)
def extension():
 assert ctx.prec==192
 geo.fixed()
 x,_=geo.run(iv('-.012','1.65'),3)
 for t,a,b in [(x.u[0],'.68','1.651'),(x.u[3],'21','22.68'),(x.t[2],'17.55','19.24'),(x.d[2],'6.96','7.34'),(x.r[2],'3.47','3.90'),(x.c[2],'3.25','3.68'),(x.l[2],'4.16','5')]:
  bounds(t,a,b)
  print(a,'<',lo(t).str(9),'to',hi(t).str(9),'<',b)
 print('PASS short-chain extension inputs')
def completion():
 F,C=polys()
 b=iv('1.64','3.38')
 bounds(F[3](b),'26','28.2')
 bounds((F[3]-F[2])(b),'7','7.6')
 bounds((C[4]-C[3])(b),'7.61','8.16')
 bounds((F[3]-C[3])(b),'3','3.92')
 bounds((C[4]-F[3])(b),'0','4.1')
 assert (F[4]-F[3])(b)>6
 q=geo.q
 Q=geo.Q
 x=r('28.2')
 assert q(x-r('.5'))/q(x)<r('1.8')
 A=q(x)-q(x+6)
 assert A>r('8e-9') and r('1.032')*q(x-r('7.6'))/A<r(8).exp()
 assert r(23)/x>r('.8')
 pad=r('.16')*r('.2')*r('1.8')
 movement=r('.04')*(r('4.1')**2-2*r('4.1')*r('.8')+2)
 last=r('8.4')**2*(Q(r('2.6'))+r(8).exp()*Q(r('4.8')))
 rest=66**2*(Q(r(5))+Q(r(8))/r('8e-9'))
 assert last<r('.50') and rest<r('.002')
 assert pad+movement+last+rest<r('1.05')
 assert q(r(26))<r('1e-7') and (r('1.65')-r('.005'))**2>r('2.7')
 print('pad, movement, predecessor, earlier, q(26)',*[v.str(10) for v in [pad,movement,last,rest,q(r(26))]])
 print('PASS completion under the phase and geometry premises')
if __name__=='__main__':
 extension()
 completion()
