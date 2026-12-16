"""Robust entry through E.2.2 in the contact coordinate.

This supplements the unchanged algebraic and Gaussian certificates. Run
via the shared supervisor. All comparisons below are interval assertions.
"""
from flint import arb as A, ctx
import os
assert __debug__
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
ctx.prec=230

def row(s):
    return tuple(map(A,s.split()))
def show(s,*v):
    print(s,*[x.str(14) for x in v],flush=True)
def phi(x):
    return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x):
    return (x/A(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def g(x):return phi(x/5)/5
def odds(a,b):
    return (q(a)/q(b)-1).log()
def between(a,b):return q(a)-q(b)

d,tau=row('1e-11 8e-13')
show('E.1 through E.2.2 state bound and penalty slope',d,tau)
a=A('.04')
assert A('1.6')/(1-(-A('1.6')*A('.99')).exp())<A('2.1')
fac=(10*d).exp()
assert fac<A('1.33')
assert (-A(100)/200).exp()/9000>A('.00006')>40*d
assert A(2)*(A('4.40')+A(25)/A('10.25')+2*d)+A('2.07')+10<28
cap=A('5e-11')
assert (tau+2*a*d)*28<cap
assert (A('.17')/a).sqrt()<A('2.07')

# I62 6.3: the tail-to-unit ratios must still cover both signs.
x=A('7.88').sqrt()
for M,C,U in [(24,'2.60','3.04'),(32,'4','3'),(0,'.20','3.125')]:
    C,u=A(C),A(U)
    ratio=5/phi(A(M)/5) if M else 5/(2*phi(A('.2')))
    roof=(2*x+C-A('3.30')-A('.20'))*(x+C)*(1+((x+C)**2-(x+A('.20'))**2)/2).exp()
    assert roof/ratio>A('1.33')>fac
    show('I62 6.3 outward or inward magnification allowed',A(M),roof/ratio)

# H62 persistence. All inputs to its upper price use normalized prefix masses.
assert 10+2*A('5.70')*A('.135')<12
old=2*d*(1+A('.08')*(A('4.15')+25/A('10.25')+2*d))
total=old+A('.125')*((12*d).exp()-1)
show('H62 movement and total debit',old,total)
assert old<cap and total<A('1e-10')
for price,target in [row('.00424379 .00424'),row('.01423108 .01420'),row('.01470274 .01420')]:
    assert price-A('1e-10')>target>cap

# Likelihood and report perturbation on the conditional prefix segment only.
assert between(A('30.86'),A('31.86'))*(-5*d).exp()>A('1e-11')
assert 2*A('.135')*(A('6.40')+A('.60'))<2
assert 2*A('.135')+A('1.20')*((4*d).exp()-1)/d<6
shift=6*d+A('6.40')*((12*d).exp()-1)
debit=2*(1+A('.20')*A('6.40'))*A('6.40')*shift
show('F decrease and common signed integral debit',shift,debit)
assert shift<A('1e-9') and debit<A('3e-8')
assert A('.2')*(A('3.16')-A('.22'))-shift>A('.4')
assert A('.00259')*(A('3.16')-A('.22'))/A('6.40')-debit>A('.001')
for t,B,ell,target,margin0,low,gap in [
        row('5.10 1.88 4.53 .2077 .000228 .36 8.06'),
        row('5.45 2.74 4.78 .219 .000547 .449 8.60')]:
    D=t+A('.04')
    H=D/2-(B-(A('.80')-A('.80').log()))/D
    margin=(t-A('.04'))**2*(Q(H)-Q(ell))-target
    long=low+A('1.02')-A('.68')-ell*(gap-ell)/25
    show('E.2.2 margins after debit',t,margin-debit,long-debit)
    assert margin-debit>margin0 and long-debit>A('.058')

# H63 admission. The odds used in the match are unperturbed by definition.
def ent(L):
    return A('.386')**2*((A('3.416')+A('.19')*L)**2+1)/8
for m,M,r,L,upper in [row('7.50 15.20 4.15 5.63 .050556'),row('15.20 23.30 4.40 8.53 .028477')]:
    low=odds(m-A('2.08'),m+A('2.75'))
    high=odds(M-A('4.36'),M+r)
    x0=m-25*A('.047')*(A('3.416')+A('.19')*L)
    num=25*(g(x0)-g(x0+r))-x0*between(x0,x0+r)
    b=A('.047')*num/between(x0-A('2.08'),x0+r)
    assert low-ent(low)>A('1.25')
    assert high<L
    show('H63 low, high and Gaussian upper shift, remaining room',low-ent(low),high,b,A('.055')-b)
    assert b+d<upper<A('.055')
assert (A('3.416')+A('.19')*A('8.53'))*2*A('.047')<A('.5')
assert A('.094')*d+A('.386')*(d.exp()-1)<d

# H63 keeps the actual prefix discrepancy. Restore the harmonic prices
# from the matching normalization and keep 1/q(T) for earlier signals.
for end,extra,loss,mult in [row('9.12 .90 .01372 .986'),row('9.60 0 .01403 .984')]:
    worst=A(0)
    for t in (A('4.40'),end):
        for L in row('1.25 8.70'):
            u=A('3.03')+A('.19')*L
            err=A('.075')*((A('.5')-u/t+(L+extra)/t**2).max(A(0))+4/(A.pi()*t**2))
            worst=worst.max(err)
    assert worst<loss and (1-loss)/fac>mult
    show('H63 worst loss and restored lower multiplier',worst,(1-worst)/fac)
upper=fac*A('1.0086')
assert upper<A('1.009') and (5*d).exp()-1<q(A('27.70'))
show('H63 restored trial multiplier and earlier mass slack',upper,q(A('27.70'))-((5*d).exp()-1))
assert 4*a*d*28<cap
assert A('.00099')-2*cap>A('.00085')
assert A('.00401')-cap>A('.00400')>cap
assert A('.0014')*(1-A('-.90').exp())<A('.00085')

# Terminal H60 and measured-wing table. These are mass ratios of the
# actual law, with all endpoints expressed in perturbed source units.
y,c=row('23.26 2.28')
R=fac*q(y+A('4.40'))/between(y-c,y+A('4.40'))
J=fac*q(y)/between(y-c,y+A('4.40'))
show('H60 ray ratio, center ray over interval',R,J)
assert R<A('.00116675')<A('.00117') and J<A('.121145')<A('.122')
assert 25/y+2*d<A('1.075')
assert 25/(y-A('4.61'))+2*d<A('1.341')
assert A('.135')*A('1.075')<A('.146')
assert A('.122')*A('.146')<A('.018')
assert A('.0405')*(A('4.61')+A('.122')*A('1.075'))<A('.193')
def logratio(t,h,k):return (between(t-h,t)/between(t,t+k)).log()
for line in ('-.96 7.54 4.75 8.77 -.554 2.202',
             '5.20 15 4.75 8.77 .765 4.384',
             '10.25 19.35 4.75 8.77 1.747 5.765',
             '15.35 27.66 5.12 9.02 2.70 8.518'):
    l,r,H,K,L,U=row(line)
    low=logratio(l,A('4.75'),K)-10*d
    high=logratio(r,A('8.77'),H)+10*d
    show('measured-wing log bounds and two slacks',low,high,low-L,U-high)
    assert (low-L).min(U-high)>A('6.84e-6')
assert between(A('19.35'),A('24.10'))*(-5*d).exp()>A('.00005')
assert between(A('27.66'),A('32.78'))*(-5*d).exp()>A('8e-9')
ray=q(A('20.90'))*fac/between(A('15.78'),A('20.90'))
mean=A('4.40')+25/A('20.90')+2*d
assert ray<A('.020') and mean<A('5.60')
assert (A('2.85')**2+A('4.25')).sqrt()<A('2.85')+A('.75')
assert 2*a*(R*mean).max(ray*(mean-A('4.96')))<A('.001024')
assert 2*a*ray*(mean+A('.75'))<A('.01016')
print('PASS robust physical inputs through E.2.2')
