"""Scalar bounds for Appendix F and the Gaussian supplement."""
from flint import arb as A,ctx
if not __debug__:
    raise RuntimeError("Run without -O")
ctx.prec=224
def c(s): return map(A,s.split())
def out(name,z,limit):
    assert z<A(limit),(name,z,limit)
    print(name,z.str(13),'<',limit)
pi=A.pi()
var=A('.036')**2/(A('.016')+A('2.56')/pi**2)
out('Panel variance',var,'.00475')
t=A('.09')
out('Centered tilt',(A('.4284')**2/3+t*t/A('.6'))*(-t-(1-t).log())/t**2,'.03975')
a,k,tau,rho,W=c('.04 .039 1.032 .968 1.0392')
assert W*tau/k< A('27.5') and W/A('3.65')<A('.285')
for w,B in zip(c('.009 .030 .0002'),[3056,917,140000]):
    assert W*tau/(k*w)<B
assert 1/A('1.62')+1/A('3056')<(k+A('.60'))/tau
u=A('.24')**2
assert u.exp()*(6+18*u+9*u**2+u**3)<A('7.5') and u*A('5.5')<A('.317')
def hermite(t):return (t-1)**2*(-A('.45')*t).exp()*(1+(A('.317').exp()-1)/3)/(2*pi).sqrt()
assert hermite(A(0)) < hermite(1+2/A('.45'))
out('Second Hermite maximum',hermite(1+2/A('.45')),'.765')
out('Tail envelope',hermite(A('5.76')**2),'.000154')
V=A('.00475')
out('Centered score',V*(V/2).exp()*(A('6.5')+A('.765')*A('18.2')+A('.000154')*90),'.098')
b=3056*(a*A('.01636'))**2-a*A('.027')/tau
assert 0<b<A('.000263')
ell=1/rho+A('1.62')*3*A('.10')/rho**2
out('Y2 debit',A('.43')*ell+917*a*a*A('.56'),'1.489')
out('Mass debit',25*max(b,(b+A('1.62')*A('1.5')*a*a)/7)+ell/10**6+A('140000')/10**12,'.01483')
eta=A('.032')
assert 2*(tau*tau.log()-eta)/eta**2 > 1-eta/3+eta**2/6-eta**3/10 > A('.9895')

def phi(x):
    return (-x*x/2).exp()/(2*pi).sqrt()
def bound(d):
    return 2*d*phi((2+54/d).sqrt())+(d**3/4+54)*phi(d/2)
out('Crossing, first endpoint',bound(A('6.5')),'.27884')
out('Crossing, second endpoint',bound(A('8.72')),'.12227')
assert A('.56')*A('3.65')*tau/k>54
assert 2*A('.032')/rho<A('.067')
assert (A('.431')/A(2).sqrt()).erfc()/2 < A(1)/3
out('Incident density',phi(A('2.91'))+phi(A('3.25')),'.00782')
assert tau*tau/A('4.15')+A('.00782')*A('.067')*tau/k < 1/A('3.65')
assert (-rho.log()-A('.032'))/A('.032')<A('.01636')
for t in [A(1)/A('6.5'), A(1)/A('8.72'), A('.875')/A('6.6')]:
    assert abs(A('.461')-A('.875')*t-pi/8-A('.011')+A('3.3')*t*t)<A('.001')
assert phi(A('2.91'))<A('.00579')
print('PASS scalar bounds for the measured comparison')
