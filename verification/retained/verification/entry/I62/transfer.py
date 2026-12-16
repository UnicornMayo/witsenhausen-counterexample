"""Zero floating point in the transition from rounded exclusions to switches."""
from fractions import Fraction as F
import os
if not __debug__: raise RuntimeError('Enable assertions')
def x(a):return F(a,100)
def out(a):return str((10**9*a).__floor__()) + 'e-9'
P=1562500000
assert F(1,40000)+F(1,640000)+F(P-1562399401,200*P)==F('0.0000268844168')
tilt=F(2,19)
def drift(i):return tilt*F(min(112,(i+1)//2),80)
assert drift(480)<x(15)
assert 127*5==635 and 138*5==690
assert tilt*(x(690)/8+F(1,80))<x(10)
for i in range(151):
    first,last=(128,137) if i==0 else ((123,143) if i<=120 else (117,150))
    assert x(5*(first-1))-drift(i)>(x(602) if i<=120 else x(570))
    assert x(5*(last+1))+drift(480)<(x(735) if i<=120 else x(770))
    if i>=96:assert i+first>218
    if i>=121:assert i+first>237
assert 218-71<=150 and 208-118<=95
# The stronger conditional path comparisons in I62 Section 4.2 are archival.
if os.environ.get('SIGNALING_EXTENDED')=='1':
    # An inner site of modulus below 4.40 has tilt at most 44/80.
    u=166923
    assert F(2,5)*1669329+F(3,5)*1669206>10*u
    assert x(1040)-x(570)<=x(475) and x(1040)-x(602)<=x(440)
    gap=(127-F(u-166822,166953-166822))/20
    g1=gap-drift(88)
    g2=F(117,20)-drift(251-118+1)
    assert g1>x(625) and g2>x(576)
    print('minimum gaps',out(g1),out(g2))
    for p,d,c in [(11,625,285),(13,576,254),(17,570,238)]:
        gain=F(38,1000)*x(d-c)**2-x(p)-x(4)*x(c)**2
        print('incoming radius',c,'margin',out(gain))
        assert gain>0
print('PASS geometric implications')
