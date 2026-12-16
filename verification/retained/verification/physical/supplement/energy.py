"""Read the frozen central row, without iterating its physical enclosure."""
from pathlib import Path
from fractions import Fraction as F
import os,json,hashlib
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
project=Path(__file__).resolve().parents[3]
panels=project/'checks/proof/I67/data'
root=project/'proof/Ordinary-lower/match'
archive=panels/'base.json'
def fetch(x,d):
 s=Path(x).read_bytes()
 assert hashlib.sha256(s).hexdigest()==d
 return json.loads(s)
velocity=fetch(panels/'motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
a=fetch(archive,"0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41")
trial=fetch(root/'trial.json','5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67')

# J70 vs E1 on exactly the retained eleven groups.
assert len(trial)==6 and len(a['pieces'])==19 and len(a['cuts'])==20
for i in range(-5,6):
 j=abs(i);o=1 if i>=0 else -1
 t=trial[j]
 c=a['pieces'][9+i]['coefficients']
 u=velocity['cs'][j]
 assert len(c)==len(t['c'])==19 and len(u)==len(t['v'])<=19
 for h in range(19):assert F(c[h])==F(t['c'][h])*o**(h+1)
 for h in range(len(u)):assert F(u[h])==F(t['v'][h])
 if j==0:
  assert all(F(x)==0 for x in t['c'][::2]) and all(F(x)==0 for x in u[1::2])
for j in range(6):
 t=trial[j]
 assert F(t['r'])==F(a['cuts'][10+j])==-F(a['cuts'][9-j])
 assert F(t['speed'])==F(velocity['cuts'][j])
print("same base and affine velocities including the reflected coefficients on groups -5 to +5")
from flint import arb as R,ctx
ctx.prec=320
def sym(x):return R(0,R(x))
def mag(x):return abs(x).upper()
def density(x):return (-R(x)*R(x)/50).exp()/(50*R.pi()).sqrt()
def survival(x):return (R(x)/R(50).sqrt()).erfc()/2
def out(label,*args):print(label,*[x.str(12) for x in args])
E=R('1e-15');a=R('.04')
assert R('.166922310095540647682618268095951')-R('.1669223100955398')<E
phase=R('.000119')
assert R('7.078e-8')*phase**2>E
assert F(trial[5]['r'])==F('40.371663110923566402207624554933947971777705')
assert abs(F(trial[4]['r'])-F('31.97209689073855'))<F('1e-12')
t=sym('.00012')
xs=[R(z['r'])+R(z['speed'])*t for z in trial]
speed=[R(z['speed']) for z in trial]
C=[R(z['c'][0]) for z in trial]
G=[v-u for u,v in zip(C,C[1:])]
assert all(0<w<R('1.4') for w in speed)
assert all(R('6.5')<g<R('8.2') for g in G)
assert all(6<y-x<9 for x,y in zip([-xs[0]]+xs[:-1],xs))
delta=R('5e-11')
assert phase+delta<R('.00012')
floor=2*G[0]*speed[0]*density(xs[0].upper())
assert floor>R('.85191')
leak=2*G[4]*R('.0227')*density(xs[4].lower()-R('.0227'))
assert leak<delta*floor and leak<R('4.01e-11')
out("eight rank derivative lower, omitted error, phase difference",floor,leak,leak/floor)
# Trial side action and phase sensitivity at equal conditional source ranks.
edges=[]
for z in trial:
 c=[R(x)+t*R(y) for x,y in zip(z['c'],z['v']+['0']*(19-len(z['v'])))]
 edges.append((sum(x*(-1)**j for j,x in enumerate(c)),sum(c)))
 B=sum(mag(x)*(j*(j+1)) for j,x in enumerate(c))/2
 L=sum(mag(R(x)) for x in z['v'])+B*R('1.4')
 assert L<R('4')
 if z==trial[4]:
  deriv=R(z['v'][0])+R(0,(sum(mag(R(x)) for x in z['v'][1:])+B*R('1.4')).upper())
  out('signed phase derivative',deriv.lower(),deriv.upper())
  assert 0<deriv<2
for j in range(5):
 jump=edges[j+1][0]-edges[j][1]
 assert 6<jump<9 and (j==4 or xs[j]<25)
assert mag(xs[4]-R('31.97209689073855'))<R('.000149')
# One normalized retained squared norm. Use the displacement 5e-11.
assert (1+8*delta/6)*(R('1.4')*delta).exp()<(1+R('1e-10'))**2
assert R('1.4')*(R('1.4')*delta).exp()*(R('8')*a*9*R('.08')).sqrt()<R('.68')
norm=(1+R('1e-10'))*R('1e-6')+delta*(R('.68')**2+4).sqrt()
assert norm<R('1.00011e-6')
assert 2*norm<R('2.001e-6')
out('retained norm',norm)
# Median trial interval: fixed half-length, translating centre, mean at equal ranks.
assert xs[0]>R('3.29') and R(1)/(R('50')*R.pi()).sqrt()<R('.08')
assert 1-2*survival(R('3.29'))-2*R('1e-6')>R('.48')
p0=sum(abs(R(x)) for x in trial[0]['c'])
v0=sum(abs(R(x)) for x in trial[0]['v'][1:])
shift=(R(trial[0]['r'])*speed[0]*p0/25+v0)*phase+R('2e-6')/R('.48').sqrt()
assert R(trial[0]['v'][0])==1 and p0<R('.118') and v0<R('.000085')
assert shift+delta<R('.000005') and shift+phase<R('.000124')
out('middle phase discrepancy and absolute middle mean',shift+delta,shift+phase)
# Outer centered moments for compact pair. Truncated Gaussian hazard >1.28.
assert (R('.03866')*R('.80'))**4*9 < R('.000009')
assert R('.000981')*R('.000009')<R('.000094')**2
assert R('.0313')**3/4<R('.000008')
# Source integrals of t^j under x=midpoint+h*t.
def power(j,l,r):
 h=(r-l)/2;m=(r+l)/2
 u=[survival(l)-survival(r)]
 for k in range(1,j+1):
  u.append(25/h*((-1)**(k-1)*density(l)-density(r)+(k-1)/h*u[k-2])-m/h*u[k-1])
 return u
from flint import arb_poly as Poly
leg=[Poly([1]),Poly([0,1])]
for j in range(1,18):leg.append(((2*j+1)*leg[1]*leg[j]-j*leg[j-1])*(R(1)/(j+1)))
def expect(c,l,r):
 u=power(18,l,r)
 v=sum((x*p for x,p in zip(c,leg)),Poly([0]))
 return sum(v[j]*x for j,x in enumerate(u))/u[0]
Q=R('31.97209689073855');Z=R('4.14635629');L=R('9.02546627')
omega=R('.00025');alpha=R('.001');kappa=R('7.078e-8')
for j in [4]:
 l=R(trial[j-1]['r'])
 r=R(trial[j]['r']);left=xs[j-1];right=xs[j]
 c=[R(x) for x in trial[j]['c']]
 mu=expect(c,l,r)
 Jl=(edges[j][0]-edges[j-1][1]).lower()
 Jr=(edges[j+1][0]-edges[j][1]).lower()
 M=survival(l)-survival(r)
 H=density(left.lower() )
 G=density(right.lower())
 A=(H/(a*Jl)+G/(a*Jr)).sqrt()
 V=H*speed[j-1]+G*speed[j]
 assert density(left.upper())*speed[j-1]>G*speed[j]
 W=(A**2/alpha+V**2/kappa).sqrt()
 N=M-(W*E.sqrt()).upper()
 assert N>0
 U=(E*(1/(N*omega)+R(2)**2/kappa)).sqrt()
 Y=mu-Q+Z
 B=(M/survival(Q)).log()-L
 B1=W*E.sqrt()/N

 out('group '+str(j),M,mu,N,U)
 out('means and logs',Y,B,Y-U,Y+U,B-B1,B+B1)
 assert U<R('.00246') and B1<R('.00228')
 assert abs(Y)<R('5e-10') and abs(B)<R('3e-9')
 assert mag(Y)+U<R('.00247') and mag(B)+B1<R('.00229')
 assert N>R('6.6825e-7')

r=lambda x: R(x)
u=r('8');t0=r('.4');w=r('.24');tau0=r('.00017');V=r('.001')
B0=(u+w)/(2*R.pi()).sqrt()*(-t0*(1-t0)*u*u/2).exp()*R.pi()*t0/(R.pi()*t0).sin()
own=(V*((V+w*w)/2).exp()+(B0*((tau0.log()+V/2)*(1-t0)).exp()).sqrt())**2
out('separated own',own)
assert r('8.054')-r('.0313')>u and u*(u+w)*t0*(1-t0)>1
assert own<r('.000019')
A=R

def data(path,digest):
 text=path.read_bytes()
 assert hashlib.sha256(text).hexdigest()==digest
 return text.decode()
def r(x):return x if isinstance(x,A) else A(x)
def mag(x):return abs(x).upper()
def sym(x):return A(0,mag(r(x)))
def interval(x,y):return r(x).union(r(y))
def density(x):return (-x*x/50).exp()/(50*A.pi()).sqrt()
def upper_density(x):return density(abs(x).lower().max(A(0))).upper()
def tail(x):return (x/A(50).sqrt()).erfc()/2
def clean(a):
 if isinstance(a[0],int):
  assert len(a)==2 and a[0]<=a[1]
  return interval(*a)/10**9
 return [clean(x) for x in a]
d0=data(root/'L63.txt','9b4a2523bf6d26b63bafd5ffe2fce5db8740a20ecb489cecf5053c3f68ceacf6')
probes={int(v.split()[2]):clean(json.loads(v.split(' ',3)[3])) for v in d0.splitlines() if v.startswith("before separation ")}
arms=[clean(json.loads(v[4:])[-1]) for v in d0.splitlines() if v.startswith('ROW [4,-57000,57000,')]
assert len(arms)==1
b=sym('.000124')
def out(*t):
 print(t[0],*[v.str(10) for x in t[1:] for v in (x.lower(),x.upper())])
for o,arm in zip((1,-1),arms[0]):
 x,dx,u,du,e,d,p,ell,X,U,shape,sig,_,_,E,z,T=arm
 H,h,s,v,E0=probes[o]
 assert d[-1]>A('7.51')
 radii=[]
 for j,width in enumerate(['.16','.18','.21','.23','.25']):
  x0=u[j]+du[j]*b+(e[j+3] if j else 0)
  radii.append(mag(x0+shape[j][0]-C[j]))
  assert radii[-1]<A('.149')
  assert mag(shape[j][0])<A(width)
  assert shape[j][1]<(A('.005') if j<4 else A('.001'))
 out('physical radii around zero-phase coefficients',*radii)
 for vj,(arg0,arg1) in zip(shape[4][:4],[(-30000,240000),(808,850),(40,48),(0,8)]):
  assert A(arg0)/10**6<vj<A(arg1)/10**6
 z=interval('4.121','4.172')
 mu=u[4]+e[7]+du[4]*b
 l=x[3]+e[3]+dx[3]*b
 Q=A('31.97209689073855');D=A('8.07401227');Z=A('4.14635629');L=A('9.02546627')
 Y=mu-Q+Z
 T=mu+z
 M=interval(tail(l.upper())-tail(T.lower()),tail(l.lower())-tail(T.upper()))
 B=(M/tail(Q)).log()-L
 c=A('.08');a=c/2
 f=interval(tail(T.upper()),tail(T.lower()))/M
 assert A('.000100')<f<A('.00017')
 assert c*(A('7.31')-z-A('.80'))*f>A('2e-7')
 assert c*A('6.35')*f+A('2e-7')<A('.00009')
 N=interval(0,'.00009')
 v=interval(0,'.000019')
 assert h-s*(z+(H-N)/c)>0
 def gain(G):
  w=Z+(G-N)/c
  return G*h+v+sym('1e-7')-a*s*w**2-A('.01849597')+(z-Z)*(A('.01752')-c*s*w-a*s*(z-Z))
 js=interval(gain(H.lower()).lower(),gain(H.upper()).upper())
 out('bounds',Y,B,js,l,T)
 assert A('-.00183')<Y<A('.00234') and A('-.00276')<B<A('.00184')
 assert A('-.00154')<js<A('.00129')
 cuts=[x[i]+dx[i]*b+e[i] for i in range(4)]
 assert cuts[0]>A('3.29')
 assert all(mag(uv-xs[j])<A('.003') for j,uv in enumerate(cuts))
 cuts+=[T]
 masses=[A('.48')]+[tail(lo.upper())-tail(hi.lower()) for lo,hi in zip(cuts,cuts[1:])]
 assert all(m>A('.0001') for m in masses[:4]) and masses[4]>A('6e-7')
 assert 2*norm/A('.0001').sqrt()<A('.00021') and 2*norm/A('6e-7').sqrt()<A('.00259')

print('PASS physical exports and conditional ranks for J74 and I67, groups 0 to 4')
