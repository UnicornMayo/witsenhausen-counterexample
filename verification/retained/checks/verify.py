"""Rational arithmetic on the endpoints and retained coefficients alone."""
from fractions import Fraction as Q

upper = Q('.166922310095540647682618268095951')
lower = Q('.16692231009554064768247581')
a, sigma = Q('.04'), 5
gap = upper-lower
assert gap == Q('1.42458095951e-22') < Q('1.425e-22') < Q('1.5e-22')
# One feasible law supplies both the localization ceiling and the final endpoint.
assert upper < Q('.16692231009555') < Q('.166923')
budget = upper + Q('3.26e-16') - Q('.16692231009554017384')
assert budget == Q('7.99842618268095951e-16') < Q('.80e-15')
assert Q('.80e-15') < Q('7.1268e-8')*Q('.000107')**2
assert Q('.80e-15') < Q('.08')*Q('1e-6')**2
print('PASS eleven-panel budget below .80 in units of 1e-15')
K = Q('1.409')
assert upper < (K-1)**2 * a * sigma**2
checks = [
    ('b10', Q('1.08459e-7'), Q('3.63e-8')),
    ('sqrt(D13)', Q('.08'), Q('4.221e-11')),
    ('norm(xi13)', Q('.00025'), Q('7.55e-10')),
    ('L1 sender discrepancy D', a/(2*K), Q('1.003e-10')),
    ('W1 action discrepancy W', a/K, Q('7.09e-11')),
]
print('PASS exact endpoint difference U-L = 1.42458095951e-22')
print('(K-1)^2*a*sigma^2 - U =', (K-1)**2 * a * sigma**2 - upper)
for name, k, bound in checks:
    print(name, 'strict price margin =', k*bound**2 - gap)
    assert k*bound**2 > gap
    assert k*bound**2 > Q('1.425e-22')

# All trial lengths use the same .008 rank-residual coefficient.
# The matching sum is zero, so a nonnegative matrix remainder suffices.
assert Q(1)/(4*Q('.008'))==Q('31.25')
t=Q('.032')
assert 1-t/3+t*t/6-t**3/10-Q('.9015')>Q('.088')
assert Q('.088')-Q('.008')==Q('.08')
assert Q('.04')*Q('4.51')**2+(Q(46,45)-Q('.81'))*Q('.59')**2/2>Q('.850')
assert Q('.092')+Q('.04')*Q('4.34')**2<Q('.846')
print("PASS common rank charge and attachment comparison")
