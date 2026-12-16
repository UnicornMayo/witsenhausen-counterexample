"""Four contact tests and two refinements using the same two moment inequalities."""
from flint import arb as R, ctx
from os import environ, fstat
from pathlib import Path
from hashlib import sha256
assert __debug__
fstat(int(environ["WITS_SHARED_SLOT_FD"]))
ctx.prec = 192
print("Attachment", sha256(Path(__file__).read_bytes()).hexdigest(), ctx.prec)
def row(values):
    return tuple(map(R, values.split()))

a,h,r,end=row('.04 .59 1.52 3.16')
p0=R('.17')
for P,H in map(row,('.17 4.40','.154 4.65')):
    assert R('.310')+2*(p0-P)>2*a*(H-h)
for P,Y,d,D,g,K,L in map(row,('.17 .17 3.60 8.60 .09 .3324 .04135',
                                '.156 .092 5.70 9.44 .099 .35875 .04')):
    assert d-r>1 and a*(d-r)**2>Y
    assert a*D+(Y-R('.27'))/D<K
    assert a+(R('.27')-Y)/D**2>L
    assert (R('.528')+R('3.5')*(p0-P))*h*h/2>g and Y-P-g<0
    assert a*(D-h)+(Y-P-g)/D<R('.310')+2*(p0-P)
for P,b in [(p0,a*R('8.80')),(p0,a*R('8.60')),(R('.154'),R('.372')),
            (R('.156'),a*R('9.44')-R('.064')/R('9.44'))]:
    for y in (r,end):
        assert 4*P+y*(b-a*y)<R('.684')+a*y*(R('8.80')-y)

v=R('.275')
for P,K,L,Q in map(row,(".17 .352 .08 .27",".154 .372 .08 .27",
                         ".17 .3324 .04135 .27",".156 .35875 .04 .27",
                         ".17 .188 0 .2077",".17 .216 0 .219")):
    # One tangent u^2 >= 2vu-v^2 at v=.275, for all six rows.
    f=Q-P-R('.115')*v**2
    g=R('.625')-R('.7')*Q-R('1.4')*P+L+R('.23')*v
    slack=4*f*g-K*K
    assert f>0 and g>0 and slack>R('.00002')
    print("risk cap and discriminant slack",Q.str(8),slack.str(10))
print("PASS contact estimates and six short-contact bounds")
