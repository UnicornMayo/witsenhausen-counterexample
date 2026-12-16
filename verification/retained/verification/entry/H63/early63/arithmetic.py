"""Rational comparisons for the rank transfer."""
from fractions import Fraction
from os import environ
if not __debug__: raise RuntimeError('Enable assertions')
def f(x):return Fraction(str(x))
def check(name,*bounds):
    q=min(bounds)
    print(name,'minimum margin down in 1e-10 units',10**10*q//1)
    assert q>0
a,b,h,w=map(f,(.04,.038,4.75,.59))
def gain(x):return b*x*x-a*(x-1)**2
check("movement",1-f(.43)**2/(1-f(.43)**2/2)**2-gain(20),
      1-f(.50)**2/(1-f(.50)**2/2)**2-gain(h/f(.43)),
      f(.31)*(2-2*w*w/3)-gain(h/f(.50)),
      b*h*h-f(.17)-a*(f(8.6)-h)**2)
for l,u,s,t in [(5.70,7.70,2.38,4.19),(6.02,7.35,2.54,4.04),
                (5.10,8.06,2.08,4.36),(5.45,8.60,2.28,4.61)]:
    l,u,s,t=map(f,(l,u,s,t))
    check('cuts '+str(l),b*(l-s)**2-f(.17)-a*s*s,b*t*t-f(.17)-a*(u-t)**2)
for p,L in [(.11,.098),(.13,.108),(.17,.132)]:
    p,L=map(f,(p,L))
    check('factor '+str(p),L*(2*a+f(.527)+f(3.5)*(f(.17)-p))-2*a)
d=f(5.7)
check('separation',(1-f(.132))*d-f(4.947),
      (b*f(.56)**2-a*f(.44)**2)*d*d-f(.11),
      (1-f(.132)*f(.56)-f(.098)*f(.44))*d-f(5.03))
L=f(.039573)
check('predecessor',d-L*f(4.19)-f(5.534), (1-L)*d-(f(.132)-L)*f(4.19)-f(5.08),
      L*f(4.04)-f(.159),f(.160)-L*f(4.04),
      (1-L)*d-(f(.132)-L)*f(.56)*d-f(5.179))
check('terminal',f(.20)-f(.04060)*f(4.61),f(.0424)-f(.0406))
assert f(1.499636)==5*f(.17)+a*f(4.03)**2
assert f(.527)*f(.59)**2/2>f(.086)
assert a*(f(3.60)-f(1.52))**2>f(.17)
assert 3*d>15 and 2*f(.59)<f(1.20) and 2*f(4.19)<f(8.68)
print('PASS')
