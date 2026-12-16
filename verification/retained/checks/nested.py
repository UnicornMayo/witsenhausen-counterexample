"""Exact scalar checks on the common trial and the measured switch bounds.
Run through checks/run.py on the same data used to evaluate the trial.
All rounding in this file is confined to the human-readable output.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json, os, sys
if not __debug__: raise RuntimeError("Keep assertions enabled")
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
root=Path(sys.argv[1]).resolve()
manifest={p:h for h,p in (line.split("  ",1) for line in (root/'verification/manifest.sha256').read_text().splitlines())}
def read(p):
    raw=(root/p).read_bytes()
    assert sha256(raw).hexdigest()==manifest[p]
    return raw
def show(label,*vals):
    print(label,*[f'{float(x):.12g}' for x in vals])
def pos(v):return list(map(F,v))
trial=json.loads(read('proof/Ordinary-lower/match/trial.json'))
base=json.loads(read('verification/price/I67/data/base.json'))
motion=json.loads(read('verification/price/I67/data/motion.json'))
cut=pos(base['cuts'])
speed=pos(motion['cuts'])
C=[pos(x['coefficients']) for x in base['pieces']]
V=[pos(x) for x in motion['cs']]
B=F('.000247')
assert len(C)==19 and len(cut)==20 and len(trial)==6
assert all(len(t)==19 for t in C)
# These data identities are already in Common.families() and model67.
for j,t in enumerate(trial):
    assert F(t['r'])==cut[10+j] and F(t['speed'])==speed[j]
    assert pos(t['c'])==C[9+j]
    assert pos(t['v'])+[0]*(19-len(t['v']))==V[j]+[0]*(19-len(V[j]))
assert cut==[-x for x in cut[::-1]]
assert all(C[9-i][k]==(-1)**(k+1)*C[9+i][k] for i in range(7) for k in range(19))
assert all(v==0 for v in V[0][1::2])
assert cut[15]<F('48.78')<cut[16]
# No re-expansion, trace sampling or polynomial root-finding.
assert 0<min(speed[:6]) and max(speed[:6])<2
assert max(sum(map(abs,row)) for row in V[:7])<2
# The eight inner cut errors are already bounded in checks/two_boxes.py.
# Carry the common phase through the first switch before taking absolute values.
for b in (F('-.060'),F('.060')):
    q4=cut[14]+b*speed[4]
    assert F('31.89')<q4<F('32.05')
    v=q4-F('4.1464')+F('8.074')
    gap=C[14][0]+b*V[5][0]-v
    err=F('.005')+F('.020')
    assert v-err>F('35.80') and F('.070')<gap-err<gap+err<F('.14')
assert F('35.80')+F('.056')+F('3.75')>F('39.50')
print('PASS moving fifth center and coverage at 39.50')
# Geometry needed on the ten-cut bracket and the smaller same-phase range.
def bounds(j,r):
    return cut[10+j]-r*speed[j], cut[10+j]+r*speed[j]
def length(n,r):
    return min(min(y-x for x,y in zip(edges,edges[1:])) for b in [-r,r]
      for edges in [[cut[k]+b*speed[min(abs(k-9),abs(k-10))] if 4<=k<=15 else (-1 if k==3 else 1)*F('48.78')
        for k in range(3 if n==13 else 4,17 if n==13 else 16)]])
assert length(11,F('.060'))>F('6.5') and length(13,B)>F('6.5')
l4,h4=bounds(4,F('.060'))
assert l4-F('.018')>F('31.86') and h4+F('.018')<F('32.08')
assert F('40.29')<bounds(5,F('.060'))[0] and bounds(5,F('.060'))[1]<F('40.46')
l4,h4=bounds(4,B); l5,h5=bounds(5,B)
assert F('31.971')<l4<h4<F('31.973') and F('40.37')<l5<h5<F('40.375')
assert max(F('31.979')-l4,h4-F('31.966'),F('40.386')-l5,h5-F('40.359'))<F('.016')
show('Two final cut intervals',l4,h4,l5,h5)
# Gaussian log mass derivative. exp(7)>2.7^7>1000.
assert sum(F(1,z) for z in [1,1,2,6,24])>F('2.7') and F('2.7')**7>1000
for A,e,c in [(F('32.11'),F('.018'),F('1.32')),(F(41),F('.016'),F('1.68'))]:
    assert A*6/25>7 and F('6.5')-2*e>6
    K=(A/25+1/A)*F(1001,999)
    show('Extreme panel entrance, log modulus, log mass change',A,K,K*e)
    assert K<c and c*e<F('.03') and F('.03')/F('.97')<F('.031')<F('.032')
# Real action comparisons. No inner action error is carried into the last two panels.
L=F('.039')
assert F('.160')+B<F('.21')
assert F('.039')*25/31<F('.032')
# Compare the first four units with a truncated exponential. exp(7.2)>1000.
assert F(41+4)/25==F('1.8') and F(5)/9-F(4)/999>F('.55')
assert 4<F('39.50')-F('32.08') and F('39.50')-F('31.86')<F('7.65')
assert F('40.386')-F('31.966')<F('8.43') and F('40.359')-F('31.979')>7
assert F('48.78')-F('40.359')<F('8.43') and F('48.78')-F('40.386')>7
for i,l,r,u,v in [(5,'36.0051','36.0052','35.894','35.906'),(6,'44.7250','44.7251','44.5947','44.625023')]:
    assert F(l)<C[9+i][0]<F(r)
    assert B*abs(V[i][0])<F('.0005')
    assert F(l)-F('.0005')-F(v)>F('.0985') and F(r)+F('.0005')-F(u)<F('.132')
early=L*(F('7.65')-F('.55'))-F('.070')
late=L*(F('8.43')-F('.55'))-F('.0985')
assert max(early,late,F('.14')+F('.032'))<F('.21')
show('Moving original centers, lower deviation, first continuation upper, final upper',F('.14')+F('.032'),early,late)
# E.7 applies the same measured-center estimate as E.3.6.
P=F('44.5947')+F('.056')+F('4.15')
show('Lower endpoint of sixth measurement',P)
assert P>F('48.80')>F('48.78')
print('PASS exact compatibility of restricted panels, mass and action bounds at the ten-cut phase')
