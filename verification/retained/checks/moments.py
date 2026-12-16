"""Exact integer verification of a directional Gaussian risk bound."""
from math import factorial
from fractions import Fraction as F
if not __debug__: raise RuntimeError('Assertions must be enabled')
def moment(k):
    return factorial(2*k)//(factorial(k)*2**k)
for p, lower in [([8,-1], F(7,19)), ([960,-270,30,-1], F(17,45))]:
    A=sum(x*moment(i) for i,x in enumerate(p))
    B=sum(x*y*(moment(i+j+1)+2*moment(i+j)) for i,x in enumerate(p) for j,y in enumerate(p))
    assert F(A**2,B)==lower
    print('weight',p,'first',A,'second',B,'reciprocal bound',lower,'risk threshold',(-2+8*lower)/3)
assert F(46,135)>F('.34')
