"""Curvature constants and two binary moments at 320 bits."""
import successor
from flint import arb as A,ctx
assert ctx.prec==320
b=vars(successor)
# Independent check of the scalar ODE constants and the I60 binary moment pair via K75.
for j,x in ((2,'.62'),(3,'1.031'),(4,'1.24')):
 y=A(j-1).sqrt()
 c=4*y*b['Q'](y)/b['phi'](y)-2
 print('curvature at',j,c.str(14))
 assert c>A(x)
p,k,u,c=b['point'](A('4.03'),A(2).log())
print('H58 two moments',p.str(14),c.str(14))
assert p>A('.7527') and c<A('5.327')
print('PASS local curvature and H58 inputs')
