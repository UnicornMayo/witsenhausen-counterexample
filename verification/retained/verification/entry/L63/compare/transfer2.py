"""Fifth panel conditional on the two wide switch bounds."""
from ranks import *
import ranks
ctx.prec=180
blob=Path(__file__).with_name('trial.json').read_bytes()
data=json.loads(blob)
right=A
P=Poly
Z=r(0)
def iv(a,b):return h(a,b)
def density(x):return g(x)
C=[list(map(r,x['c'])) for x in data]
r0,slopes=(ranks.a[k] for k in ('cuts','speed'))
for key,f in [('cuts','r'),('speed','speed'),('actions','c'),('derivatives','v')]:
 assert ranks.a[key]==[row[f] for row in data]
assert hashlib.sha256(blob).hexdigest()=="5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67"
assert all(r(x)>0 for x in slopes) and all(C[i+1][0]>C[i][0] for i in range(5))
def show(k,*a):print(k,*[x.str(12) for x in a],flush=True)
a=r('.04')
def fifth():
 # Conditional on both fourth measurements and both broad switch bounds at one phase.
 b=pm(r('.060'));d=r('.0165')
 x=right[4](b);w=right[5](b)
 t=x+pm(d);cut=r('39.50')
 assert r('31.89')<x<r('32.05') and t<r('32.08') and w>r('40.29')
 # Error carried by the measured mean of group 4 and by the L23 spacing.
 mu=x-(r('4.14635629')+r('.04701')*b)+pm(r('.00265'))
 gap=r('8.07401227')+r('.09158')*b+pm(r('.0179'))
 # Use affine dependence, avoiding double payment for the phase.
 p0=right[4]+P([-r('4.14635629')+r('8.07401227'),-r('.04701')+r('.09158')])
 old=p0(b)+pm(r('.00265')+r('.0179'))
 show('measured fifth mean',lo(old),hi(old))
 assert r('35.799')<old<r('36.001')
 assert old-r('.0313')+r('3.75')>cut
 assert (r('4.75')+r('4.40'))*r('.03866')<r('.354')
 assert (right[5]-right[4])(b)+d<r('8.47')
 m=q(hi(t))-q(cut)
 assert m>r('6.5e-11')
 delta=q(cut)/m
 drift=2*r(.354)*delta
 assert drift<r('.00001520')
 assert r('.0313')+drift<r('.045') and r('8.47')*r('.03866')+drift<r('.34')
 assert (1+delta)*r('.000981')+delta*r('.354')**2<r('.0012')
 assert r('8.04')<gap+pm(drift)<r('8.11')
 relative=d*(hi(t)*d/25).exp()*(hi(x)/25+1/lo(x))/(1-q(lo(w))/q(hi(x)))
 assert relative<r('.0225')
 L=r('9.02546627')+r('.46110')*b+pm(r('.00324')+r('1.34')*d)+iv(0,delta)
 assert hi(t)/25+1/lo(t)<r('1.34')
 assert r('8.94')<L<r('9.11')
 # density bound at the trial cuts and true legendre jump lower 6
 weight=C[5][0]-C[4][0]
 chi=(2*weight**2*density(lo(x))/(a*6)).sqrt()
 assert chi<r('.001')
 show('m, drift, relative, log ratio endpoints, phase multiplier',m,drift,relative,lo(L),hi(L),chi)
if __name__=='__main__':
 fifth()
 print("PASS outer transfer conditional on both switch estimates")
