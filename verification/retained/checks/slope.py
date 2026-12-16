"""Join and endpoint checks. loss is the formula in H64, using full_width.py. Decimal inputs are exact."""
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


def variance(t):
    h=25*g(t)/q(t)
    return 25-h*(h-t)
def slack(p,w,V,r,L,epsilon):
    J,C=loss(w,w,V,r,L)
    return a("2.08")-epsilon-J-C-a(".08")/p

def odds(t,h):return q(t+h)/(q(t)-q(t+h))
for line in ['31.66 .546','31.95 .542','40.09 .357']:
    t,v=row(line)
    show('variance',t,variance(t)); assert variance(t)<v
assert a("7.07")-a("1.18")**2/(4*a("7.07"))>a("6.90")
for line in [
 '5 2.20 3.40 1.049 8.97 .546 .000386 2.40 .26',
 '5 3.40 4 1.130 8.97 .546 .000061 2.85 .19',
 '5 4 4.40 1.18 8.97 .546 .000024 3.10 .006',
 '6 2.20 4.40 1.18 9.50 .357 .000049 3.25 .35']:
    group,h,k,W,H,v,r,L,b=row(line)
    t,c=row("31.67 3.39") if group==5 else row("40.52 3.46")
    assert odds(t,c+h)<r
    assert (W*1000).unique_fmpz() == min(1180,590+135*int((k*100).unique_fmpz())//100) and int((k*100).unique_fmpz())%20==0
    for p in [a(".047"),W/H,A(1)/3]:
        w=min(W,H*p)
        margin=slack(p,w,v*p*p,r,L,a(".00087"))
        show('coarse',group,h,p,margin);assert margin>b
assert odds(a("31.67"),a("7.14"))<a(".000035")
assert odds(a("31.66"),a("7.60"))<a(".0000201")
assert odds(a("40.52"),a("7.61"))<a(".0000014")
for line in [
 '5 7.60 .546 .000035 3.70 .03866 .00067',
 '5 8.97 .546 .0000201 3.70 .03866 .00067',
 '6 9.50 .357 .0000014 4.30 .03854 .00018']:
    group,H,v,r,L,m,b=row(line)
    for p in [m,a(".047")]:
        margin=slack(p,H*p,v*p*p,r,L,a(".00087"))
        show('fine',group,H,p,margin);assert margin>b
# The fifth cut, mass, support and risk bounds are checked in Switch.py.
for line in ['31.966 .03865 .0313 .000981 .000094 .000009 .000008','40.09 .03854 .0241 .000581 .000045 .0000031 .000004']:
    t,p,h,v,j,k,b=row(line)
    B=25*p/t
    show('moments',t,B,B**2,3*B**3,9*B**4,h**3/4)
    assert B<h and B**2<v and 3*B**3<j and 9*B**4<k and h**3/4<b
lo,hi,l,L=row("44.5947 44.625023 .0176 .03854")
T,R=row('40.359 40.386')
lb=(l*(lo-R)-a('.0241'))/(1-l)
ub=L*(hi-T)/(1-L)
P=lo+lb+a('4.15')
show("sixth",lb,ub,P,odds(R,P-R))
assert lb>a('.050') and ub<a('.172') and P>a('48.79424') and odds(R,P-R)<a('.000000256')
assert hi+ub+a('4.4')<a('49.75') and ub+a('4.40')<a('4.794')
# unrounded joint budget
budget=a(".166922310095540647682618268095951")-a(".16692231009554017380")+a("3.303e-16")
assert budget<a(".9")**2*a("1e-15")
show("budget",budget)
print('PASS')
