"""Independent Gaussian checks for refitted suffix interventions. Decimal inputs are exact."""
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

import flint

import math
def moment(q0,k):
    xs=[Q(q0)/phi(q0),1-q0*(Q(q0)/phi(q0))]
    for i in range(2,k+1):xs.append((i-1)*xs[i-2]-q0*xs[i-1])
    return xs[:k+1]
def approx(d,B,k=2,n=26):
    d,B=a(d),a(B)
    # q = y - d/2 - B/d. q<0 has parameter d/2-B/d, q>0 d/2+B/d.
    c=d/2-B/d; piv=d-c
    tensor=[[],[]]
    for ix,y in enumerate((c,piv)):
        res=[A(0)]*(k+1)
        for j in range(n):
            coeff=sum(math.comb(i,j)*(1<<(n-i-1)) for i in range(j,n))
            z=A(coeff)*((-1)**j)/(1<<n)
            for r,v in enumerate(moment(y+j*d,k)):res[r]+=v*z
        tensor[ix]=res
    # 1/(1+x) = truncation / (1-((1-x)/2)^n)
    factor=A(1).union(A(1)/(1-A(2)**(-n)))
    out=[(tensor[1][r]*factor+(-1)**r*tensor[0][r]*factor) for r in range(k+1)]
    return d*d*phi(c)*out[0],[t/out[0] for t in out]
def binary(d,B,n=26):
    d,B=a(d),a(B)
    risk,m=approx(d,B,2,n)
    return risk,1/d-d/4+((B/d)**2+2*B/d*m[1]+m[2])/d, a('.5')-(B/d+m[1])/d

def entry():
    d,L,h,k=row("8.074 9.02546627 .005 .014")
    f,D,B=binary(d,L)
    x=d-h
    H=1/4+1/(x*x)+3*((L+k)**2+pi*pi)/(x**4)
    K=1/(x*x)
    J=(K*H).sqrt()
    p=h*abs(D)+k*abs(B)
    m=H*h*h/2+J*h*k+K*k*k/2
    u=J*h+K*k
    lo=f*(-p-m).exp()*(1-B-u)*a('.9966')-a('2e-10')
    hi=f*(p).exp()*(1-B+u)*a('1.0086')+a('.0001540002')
    show('binary',f,D,B,H,K,J)
    show('entry',lo,hi)
    assert lo>a('.087') and hi<a('.093')
def trial(ell,o,O,r,d,w,l,V,u,j,F,h):
    ell,o,O,r,d,w,l,V,u,j,F,h=map(a,(ell,o,O,r,d,w,l,V,u,j,F,h))
    T=o+r;U=O+r;B=(q(ell)/q(U)).log()
    f,D,K=binary(d,B)
    b=d/2+B/d
    Y=h
    assert b+4/d<F and Y<b
    delta=V*((F*w).exp()-1-F*w)/w**2+u*(F*h).exp()
    nearby=f*(1+delta*K)+((d+l)**2-d*d*(1-sigmoid(d*(Y-b))))*Q(d-Y)
    J=d+j; C=1/q(U); z=J/2-C.log()/J
    assert z>3 and J-z>3
    far=J*J*C*Q(J-z)+((J-2*z)**2+4)*Q(z)+4*(J-z)*phi(z)
    def m(x):return 25*g(x)/q(x)-x
    motion=a('.04')*((d-r)**2-2*(d-r)*m(U)+25-T*m(T))
    upper=motion+nearby+far
    if h>a('.5'):
        price=a('.04')*(r**2-a('.03866')*(U-ell)**2)+a('.087')-a('.08')*h*(r-a('4.4')-a('.034'))
        assert price>a('.8866')
    else:
        price=a('.04')*(r-a('.25'))**2+a('.103')-a('.05')**2
    low=(price.sqrt()-a('.2')*m(T))**2
    show('trial',T,U,d,B,b+4/d,delta)
    show('new',nearby,far,motion,upper)
    show('old',price,low,low-upper)
    assert low-upper>(a('.0464') if h>a('.5') else a('.0052'))
entry()
trial(*row('31.964 35.89 35.91 4.85 8.90 .347 .0313 .000817 .000035 7.80 6.5 .65'))
trial(*row('40.37161 44.60852 44.60879 5 9.475 .367 .0241 .000581 .00000029 8.35 7 .30'))

def contact():
    t=a('.59')
    assert a('.526')+a('.06')*(a('3.5')-t*t/2)>a('.72')
    assert a('.310')+a('.06')*t*(a('3.5')-t*t/2)>a('.08')*(5-t)
    # .16+.282u+.115u^2 > .40t-.08u
    assert 4*a('.16')*a('.362')>a('.4')**2
    l,r=row('1.09 1.52')
    omega=A(2).sqrt()*(r-l)
    y=a('.11')+a('.04')*r*(10-r)
    top=a('.08')*(5-r)*omega.cos()+A(2).sqrt()*(y-a('.31'))*omega.sin()
    low=a('.460')+l*(a('3.5')-l*l/2)*a('.06')
    show('backward',top,low)
    assert top<low
    assert a('.44')+a('.048')*a('3.16')<a('.68')
    assert a('.0177')*(a('35.89')-a('31.981'))-a('.0313')>a('.034')
    assert a('.03866')*(a('35.91')-a('31.964'))/(1-a('.03866'))<a('.16')
    assert a('.16')+a('.1')*a('4.85')<a('.65')
contact()
