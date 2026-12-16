"""Independent scalar reconstruction for the thirteen-group physical entry.
No I67 or E solver import. Every bracket includes both signs of one phase."""
import os,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from flint import arb as A,ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=256
project=Path(__file__).resolve().parents[3]
source=project/'checks/proof/I67/data'
def fetch(file,digest):
 folder=project/'proof/Ordinary-lower/match' if file=='trial.json' else source
 t=(folder/file).read_bytes()
 assert hashlib.sha256(t).hexdigest()==digest
 return json.loads(t)
base=fetch('base.json','0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41')
motion=fetch('motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
trial=fetch('trial.json','5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67')
def q(t):return (t/A(50).sqrt()).erfc()/2
def p(t):return (-t*t/50).exp()/(50*A.pi()).sqrt()
def pm(t):return A(0,A(t))
def hi(t):return t.upper()
def lo(t):return t.lower()
def mag(t):return hi(abs(t))
def out(s,*x):print(s,*[v.str(12) for v in x])
a=A('.04');B=pm('.000247');small=pm('.00012');X=A('48.78')
q0=[A(x) for x in base['cuts'][10:17]]
speed=[A(x) for x in motion['cuts'][:6]]
t=[x+v*B for x,v in zip(q0,speed)]+[X]
assert len(t)==7 and q0[5]<X<q0[6]
assert all(0<v<A('1.4') for v in speed)
C=[A(row['coefficients'][0]) for row in base['pieces'][9:16]]
D=C[:5]+[A('36.05'),A('44.76')]
def evalleg(c,x):
 p=[A(1),x]
 for j in range(2,len(c)):
  p.append(((2*j-1)*x*p[-1]-(j-1)*p[-2])/j)
 return sum(y*z for y,z in zip(p,c))
def variation(c,k):
 return sum(abs(y)*i*(i+1)/2 for i,y in enumerate(c) if i>=k)
M=[];ends=[]
for i in range(7):
 c=base['pieces'][9+i]['coefficients']
 v=motion['cs'][i]
 assert len(c)==19 and len(v)<=19
 assert F(base['cuts'][9-i])==-F(base['cuts'][10+i])
 assert [F(z) for z in base['pieces'][9-i]['coefficients']]==[F(z)*(-1)**(j+1) for j,z in enumerate(c)]
 if i==0:assert all(F(z)==0 for z in v[1::2])
 if i<6:
  assert all(list(map(F,row))==list(map(F,trial[i][word])) for row,word in ((c,'c'),(v,'v')))
  assert F(base['cuts'][10+i])==F(trial[i]['r']) and F(motion['cuts'][i])==F(trial[i]['speed'])
 c=list(map(A,c));v=list(map(A,v))
 h=A(1) if i<6 else (X-q0[5])/(q0[6]-q0[5])
 # Restrict the fixed polynomial BEFORE adding velocity in the new variable.
 left=evalleg(c,A(-1))+B*evalleg(v,A(-1))
 right=evalleg(c,2*h-1)+B*evalleg(v,A(1))
 l=-t[0] if i==0 else t[i-1]
 r=t[i]
 slope=2*(h*(c[1]-variation(c,2))-mag(B)*variation(v,1))/(r-l)
 assert 6<r-l<A('8.6') and slope>A('.028')
 assert left<right and right-left<A('.28')
 assert left>D[i]-A('.21') and right<D[i]+A('.21')
 ends.append([left,right])
 M.append((q(hi(l))-q(lo(r))).union(q(lo(l))-q(hi(r))))
 assert M[-1]>0
 out('trial '+str(i)+' slope, outward displacements, mass',lo(slope),lo(left-D[i]),hi(right-D[i]),lo(M[-1]))
for i in range(6):
 gap=D[i+1]-D[i]
 assert A('6.54')<gap<A('8.8')
 slack=gap*(gap/2-A('2.80'))-mag((M[i]/M[i+1]).log())-(A('1.032')/A('.968')).log()
 assert slack>A('.8974') and ends[i+1][0]-ends[i][1]>6
 out('spacing margin and jump '+str(i),lo(slack),lo(ends[i+1][0]-ends[i][1]))
# Eight central phase edges are edges 2..9 in zero based thirteen-group indexing.
# The omitted two weights are constant-coefficient gaps on 4 to 5.
slope=sum(2*(C[i+1]-C[i])*speed[i]*p(hi(t[i])) for i in range(4))
spill=(2*(C[5]-C[4])**2*p(lo(t[4]))/(6*a)).sqrt()
assert slope>1 and spill<A('.00026')
out('retained derivative magnitude, omitted coefficient',slope,spill)
# Direct check from projected physical cut uncertainty .003 per internal cut of |i|<=4.
# The center contributes the errors of its two adjacent cuts; the other wing is reflected.
def movement(u,dx):return q(lo(u)-dx)-q(lo(u))
err=[movement(u,A('.003')) for u in t[:4]]+[movement(t[4],A('.0227')),movement(t[5],A('.016')),A(0)]
actual=[hi((err[i]+err[max(i-1,0)])/M[i]) for i in range(7)]
out('relative mass changes using .003, .0227, .016',*actual)
assert all(x<A('.004') for x in actual[:5])
assert (movement(t[3],A('.003'))+movement(t[4],A('.0238')))/M[4]<A('.004')
assert max(actual[:5])<A('.003026')
assert actual[5]<A('.030169') and actual[6]<A('.026594')
# Independent old-rank test used in the I67 statement.
test=[A('1.30e-6')*(p(lo(u))/(6*a)).sqrt() for u in t[:4]]+err[4:5]
rank=[hi((test[i]+test[max(i-1,0)])/M[i]) for i in range(5)]
out('relative mass changes using old rank errors',*rank)
assert all(x<A('.004') for x in rank)
assert A('.0155')+mag(speed[5]*B)<A('.016')
# More tolerant hazards and widths with no outer quadrature.
assert A('31.97')<t[4]<32 and A('40.37')<t[5]<A('40.38')
assert A('.0188')+mag(speed[5]*small)<A('.0191')
def odds(l,r):
 return 1/(((lo(r)**2-hi(l)**2)/50).exp()-1)
def inflate(u,x):
 return ((hi(u)/25+1/lo(u))*A(x)).exp()-1
d4=inflate(t[4],'.0238');d5=inflate(t[5],'.0191')
e5=d4+(d4+d5)*odds(t[4],t[5]);e6=d5*(1+odds(t[5],X))
assert e5<A('.032') and e6<A('.032')
out('Mills comparison .0238, .0191',e5,e6)
L=A('.03866');ell=A('.0167')
T=A('31.964');R0=A('40.35');R1=A('40.391')
assert R0<q0[5]+pm('.0188')<R1
assert A('35.871')-L*25/T>D[5]-A('.21')
assert A('35.93')+L*(R1-T)<D[5]+A('.21')
assert A('44.575')-L*25/R0>D[6]-A('.21')
assert A('44.641')+L*(X-R0)<D[6]+A('.21')
assert A('48.78')<A('44.575')+A('4.15')+A('.058')
a0=A('44.575')-L*25/R0-R1
e=25/R0
s=ell*(a0-e)-(L-ell)*e*(-a0/e).exp()
assert s>A('.059')
out('fixed-point excess, guaranteed measurement end',s,A('44.575')+s+A('4.15'))
# Exact endpoint conventions: open groups suffice up to null sets.
assert A('35.89192')+A('8.710')-A('.011')>A('44.575')
assert A('35.90763')+A('8.710')+A('.011')<A('44.641')
# Post-I67 consequences at either root.
upper=A('.166922310095540647682618268095951')
lower=A('.16692231009554064768247581')
slack=upper-lower
phase=(slack/A('1.08458e-7')).sqrt()
cut=(slack/A('.006')).sqrt();profile=(slack/A('.00025')).sqrt()
assert phase<A('3.63e-8') and cut<A('1.542e-10') and profile<A('7.55e-10')
assert spill*cut/slope<A('4.01e-14')
out('conditional phase, cut energy root, action norm, phase distance',phase,cut,profile,spill*cut/slope)
print('PASS thirteen-group geometry and phase. No price or continuation is verified here.')
