"""Label comparison and Gaussian tails. No imported producer code."""
from pathlib import Path
from fractions import Fraction as F
from contextlib import redirect_stdout
from io import StringIO
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
with redirect_stdout(StringIO()):
    from AxisRaw import raw,q,gamma,show,arb,X,Z,C,V,radius,endpoint,trace,coeff

B=radius
smooth=arb(0)
mass=arb(0)
w_smooth=arb(0)
w_mass=arb(0)
for i,(c,v) in enumerate(zip(C,V)):
    l,r=X[i:i+2]
    u,w=Z[i:i+2]
    lo=q(l+B*u)-q(r-B*w)
    hi=q(l-B*u)-q(r+B*w)
    m0=q(l)-q(r)
    assert lo>raw('3.39e-16') and hi<raw('1.000001')*lo
    assert raw('.969')*lo>raw('3.2e-16')>(-raw(36)).exp()
    assert abs(v[0])<2 and abs(c[0]-coeff[i+3][0])+sum(map(abs,c[1:]))<F('.14')
    gl=gamma(abs(l)-B*u)
    gr=gamma(abs(r)-B*w)
    assert (gl+gr)/lo<raw('1.64')
    md=(raw(w)*gamma(abs(r)-w*B)-raw(u)*gamma(abs(l)+u*B)).max(
        raw(u)*gamma(abs(l)-u*B)-raw(w)*gamma(abs(r)+w*B))
    mass+=md**2/lo
    # For fixed conditional rank, 0 <= x' <= max endpoint velocity.
    # Upper bound on positive coordinate contribution and lower derivative.
    W=max(u,w)
    D=abs(w-u)
    length=r-l-B*D
    slope=sum((k*(k+1)//2)*(abs(x)+B*abs(y)) for k,(x,y) in enumerate(zip(c,v)))
    p=c[1]-B*abs(v[1])-slope+abs(c[1])+B*abs(v[1])
    assert p>0 and v[0]-sum(map(abs,v[1:]))-2*W*slope/length>0
    vel=sum(map(abs,v))+2*D*slope/length
    assert vel<F('1.43')
    smooth+=m0*raw(vel)**2
    weight=raw('4.64')-2*(raw('.969')*lo).log()
    assert (raw(3).sqrt()+raw('.42'))**2<raw('4.64')<weight<80
    w_smooth+=weight*m0*raw(vel)**2
    w_mass+=weight*md**2/lo
    if i>0:
        assert min(trace(i,-1,b)-trace(i-1,1,b) for b in (-B,B))>F('6.12')
show('sum of squared speed over reference mass, sum of squared mass speed over mass',smooth,mass)
assert smooth<raw('1.020') and mass<raw('.036')
assert raw('1.02')**2>max(raw('1.031')*raw('1.000001'),raw('1.000001')/raw('.969'))
rank=2*raw('1.64')/((1+raw('.969').sqrt())**2*raw('.04')*raw('6.12'))
assert rank<raw('3.5')<raw(1020)*raw('.006')
assert F('1.02')/4==1020*F('.00025')
A=(raw('.036')+raw('1.020')*raw('1.02'))/4
H2=raw('1.425e-22')*(1020+A/raw('1.08459e-7'))
show('rank coefficient, squared phase factor, total H',rank,A,H2.sqrt())
assert H2.sqrt()<raw('1.89e-8')

# Exterior actions occupy disjoint labels. Each has movement cost <= U-L.
P=2*q(endpoint)
EX2=2*(25*q(endpoint)+25*raw(endpoint)*gamma(endpoint))
R=raw('7.044')
assert (R-5)**2>raw('.167')/raw('.04')
ES2=2*EX2+2*raw('1.425e-22')/raw('.04')
W=4*((1+R**2)*P+ES2)
show('exterior mass, source second moment, one signal second moment, score weight term',P,EX2,ES2,W)
assert 2*P<raw('4e-22') and W<raw('4e-18')
h=raw('1.89e-8')**2
post=(3*h+raw('4e-22')).sqrt()+(((raw(3).sqrt()+raw('.42'))**2+72)*h+raw('4e-18')).sqrt()
show('full score RMS on either output',post)
assert post<raw('2e-7')
print('PASS full posterior RMS <2e-7 from raw trial and retained comparison')

# Retain regional weights without using fourth moments of the velocity.
assert raw('1.031')*raw('1.000001')<raw('1.016')**2
assert (1+raw('.969').sqrt())**2>raw('3.93')
Bweighted=(w_mass+raw('1.016')*w_smooth)/4
show('weighted squared velocity, mass speed, phase factor',w_smooth,w_mass,Bweighted)
weighted2=raw('1.425e-22')*(1020*80+Bweighted/raw('1.08459e-7'))
total=(3*H2+raw('4e-22')).sqrt()+(weighted2+raw('4e-18')).sqrt()
show('regional weights, full score RMS on either output',total)
assert total<raw('8.5e-8')
print('PASS full posterior RMS <8.5e-8 using regional weights')
