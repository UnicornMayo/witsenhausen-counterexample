"""Independent Gaussian checks for the late continuation. Decimal inputs are exact."""
import os
if not __debug__ or not os.getenv("WITS_SHARED_SLOT_FD"): raise RuntimeError('supervised with assertions only')
from flint import arb as A,ctx
ctx.prec=272
def a(x): return x if isinstance(x,A) else A(str(x))
def row(s): return tuple(map(a,s.split()))
pi=A.pi()
def phi(t):return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t):return (t/A(2).sqrt()).erfc()/2
def q(t):return Q(t/5)
def g(t):return phi(t/5)/5
def show(*arg):print(*[x.str(12) if isinstance(x,A) else x for x in arg])
def sigmoid(t):return 1/(1+(-t).exp())
def loss(w,x,V,r,L):
    B=r*(w+a(.607))*(w*w/2).exp()
    D=r*(w+a(1.607))*(((1+x)**2+V)/2).exp()
    tail=4*(1+1/(L*L-1))*Q(L)+w*(4+w*L)*phi(L)
    j=(4+2*w*w)*V*(V/2+w*x).exp()
    aux=sum(y*L**(k+1)*(1/A(k+1)+((L*x).exp()-1)/(k+2))
            for k,y in enumerate([2,5*w,4+2*w*w,2*w]))
    extra=(4+2*w+D)*(w+a(1.607))*x.exp()
    C=2*w*B+B**2/2+tail+r*phi(A(0))*((x*x+V)/2).exp()*(aux+extra)
    return j,C

def grade(m,c,C,R,d,slope,lossmax,vmax,loPrice):
    m,c,C,R,d,slope,lossmax,vmax,loPrice=map(a,(m,c,C,R,d,slope,lossmax,vmax,loPrice))
    def odds(h):return q(m+h)/(q(m-c)-q(m+h))
    r=odds(a('2.2'))
    show('mass',m,r,odds(R),q(m)/(q(m-c)))
    assert odds(R)<lossmax and q(m)/q(m-c)<a('.019')
    u=a('.59');z=a('.255');L=a('3.25')
    for v,b in [(u,True),(z,True),(z,False)]:
        w=v+u
        V=v*v/4+a('.019')*(a('.097')*v+a('.019'))
        x=v+a('.002') if b else w
        J,K=loss(w,x,V,r,L)
        H=a('2.08')-a('.00087')-J-K-(a('.08')*C/v if b else a('.08')/a('.047'))
        show('broad',v,b,J,K,H)
        assert H>a('.078')
    L=a('4.30')
    for P in [a('.047'),slope]:
        w=(C+d)*P
        x=w
        V=(P*vmax)**2
        J,K=loss(w,x,V,lossmax,L)
        H=a('2.08')-a('.00001')-J-K-a('.08')/P
        show('final',P,w,x,V,J,K,H)
        # H72. Check each printed margin, including both endpoints on both rows.
        required=('.37234','.00080390') if m<45 else ('.37463','.00168947')
        assert H>a(required[0 if P>a('.046') else 1]) and w<a('.46')
    assert w<(a('.367') if m<45 else a('.370'))
    start=a('40.76') if m<45 else a('49.61')
    mass=a('1e-17') if m<45 else a('1e-23')
    e=loPrice+a('.04')*slope*C**2
    Z=(-(2*mass.log())+a('.37')**2).sqrt()
    b=a('3.30')
    M=[Q(b),phi(b)]
    for i in range(2,5):M.append((i-1)*M[i-2]+b**(i-1)*phi(b))
    top=2+(b*b-1)*e+2*sum(y*(M[i+2]-b*b*M[i]) for i,y in enumerate([Z**2,4*Z,4]))
    show('upper',e,Z,top,a('.08')/(a('.08')+top))
    assert q(start)-q(m+R)>mass
    assert a('.08')/(a('.08')+top)>a('.0176')
grade(*row('43.98 3.46 5.10 4.15 4.40 .03854 .00000140 .625 .155'))
grade(*row('53.28 3.68 5.276 4.30 4.30 .03853 .000000036 .507 .1475'))


print("PASS with full width on both measurement rows.")
