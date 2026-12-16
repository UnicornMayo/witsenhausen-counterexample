"""Closed lower bound on the next cut using one harmonic Jensen support."""
import os
if not __debug__: raise RuntimeError('Enable assertions')
from flint import arb as R,ctx
def d(x):return x if isinstance(x,R) else R(str(x))
def survival(x):return (x/R(50).sqrt()).erfc()/2
def threshold(l,L,h):
    def passes(b):return (l-h)*(l/2+(b-L)/l)>1+(-b).exp()
    t=d('1.5')
    assert passes(t)
    a=-25;b=15
    while b-a>1:
        c=(a+b)//2
        if passes(R(c)/10):b=c
        else:a=c
    return R(b)/10
def harm(t,L,b,h):
    # w log odds for the two-site comparison
    y=(b/2).exp();m=y.atan()-y/(1+y*y)
    Z=R.pi()/2-m
    C=(R.pi()/2*(L*L-4*L+R.pi()**2)-m*(L-b)**2)/Z
    assert b<L and Z>0 and C>0
    H=Z*(t-h)**2/t*(-t*t/8+L/2-C/(2*t*t)).exp()/(2*R.pi()).sqrt()
    k=t/4+1/t-2/(t-h)-C/t**3
    kp=R(1)/4-1/t**2+2/(t-h)**2+3*C/t**4
    return H,k,kp
def supported(L,p,h):
    t0=d('4.60')
    s=(d('24.6')+d('3.72')*L).sqrt()
    t1=(s-d('1.28')).max(t0)
    b=threshold(t1,L,h)
    bb=threshold(t0,L,h)
    H,k,kp=harm(s,L,b,h)
    assert s>=t1 and s<d('9.3')
    assert k>0 and k*k>kp and harm(t1,L,b,h)[0]>H*(1+k*(s-t1))
    J=harm(t0,L,bb,h)[0].min(harm(t1,L,bb,h)[0])
    A=(H*(1+k*s)-p)
    assert A>0
    upper=(A/d('.04')).sqrt()-H*k/d('.08')
    lower=t0/2+(J-p)/(d('.08')*t0)
    return lower.min(upper).min(d('4.19')).lower()
def bound(q,c,p,z=False):
    # q = lower incoming threshold, c = lower distance to mean, p >= e(mean).
    q,c,p=map(d,[q,c,p])
    p=p.upper().min(d('.27')).upper()
    h=d('.135');v=d('.005');r=d('.364');xx=d('6.5')
    assert v*(v/2).exp()*(((xx*r).exp()-1)/r).max(xx+r/2)<h
    assert d('9.30')/2-d('.27')/(d('.08')*d('9.30'))>d('4.19')
    for x in (d('4.60'),d('9.30')):
        assert x/2+d('12.70')/x<xx
    a=d('2.65').lower()
    for j in range(5):
        L=((survival(q)/survival(q+c+a)-1).log()-d('.003')).lower().min(d('10.2')).lower()
        if not L>d('2.50'):return a
        a=a.max(supported(L,p,h)).lower()
    if z:print('lower',*(x.str(9) for x in (q,c,p,a,L)))
    return a
if __name__=='__main__':
    ctx.prec=160
    for q,c,p in [(15.35,2.08,.27),(15.35,3.1,.27),(17.7,3.42,.125),(18,3.46,.11),(20.2,3.54,.11),(22.65,3.6,.11),(24,3.62,.10),(25,3.69,.10),(27.66,4.81,.07)]:
        bound(q,c,p,True)
    print('PASS')
