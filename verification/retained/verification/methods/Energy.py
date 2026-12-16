"""Exact arithmetic for the optional Energy.patch. Supervised like the main replay."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from os import environ
if not __debug__ or 'WITS_SHARED_SLOT_FD' not in environ:
    raise RuntimeError('Run without -O inside the shared supervisor')
def row(s): return tuple(map(F,s.split()))
print("Energy.py",sha256(Path(__file__).read_bytes()).hexdigest())
z,c=row('2.5 1.1494')
A,B=[F(1),1+z],[F(0),F(1)]
for n in range(2,8):
    for t in (A,B): t.append((z+4*n-3)*t[-1]-(2*n-2)*(2*n-3)*t[-2])
lb=-2+4*z*B[-1]/A[-1]
assert lb>c>(1+z)*F('.27')
print("Hermite A7, B7 and lambda lower bound",A[-1],B[-1],lb)
assert F('.0053')>F('.37')*(F('.17')-F('.1557'))
assert F('.08')*(F('7.31')-F('3.946'))==F('.26912')
for data in ('.1557 .26912 .233','.17 .188 .210','.17 .216 .223'):
    P,K,Q=row(data)
    assert 0<P<Q<F('.27')
    gap=(Q-P)*(2*c-(1+z)*(Q+P))-K*K
    assert gap>F('.0001')
    print("P K Q",data,"squared derivative slack",gap)
assert F('.03866')<F('.274')<1
d=F('.152')+F('.03866')*F('4.40')+F('.274')*(F('.45')-F('.152'))
print("Continuation upper",d)
assert d<F('.404')<F('.461') and F('7.55')-F('.461')>F('7.07')
assert F('7.55')-F('.00002275')>F('7.54')
assert F('9.44')-F('7.55')<F('3.16')
assert F('40.09')>F('31.66') and F('3.59')>F('3.39')
assert F('40.09')+F('3.59')>F('35.06')
assert F('5.10')+F('4.40')==F('9.50')
assert F('.155')+F('.04')*F('.047')*F('5.10')**2<F('.204')<F('.212')
assert F('35.894')+F('8.10')>F('43.99')>F('43.76')
print("PASS all three short-contact refinements at stated ceilings and the common pre-length inputs")
