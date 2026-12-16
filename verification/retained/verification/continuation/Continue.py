"""Directed checks for the two occupations and three switch brackets.

Use the physical bounds and price corrections in Appendix E and Entry §8.
The comparisons at T and R use the occupation integrals at those same
groups, with rational enclosures for the changes in odds and spacing.
Run from the project root with python3 -B verification/continuation/Continue.py.
"""
from pathlib import Path
from flint import arb as A,ctx
from hashlib import sha256
from fractions import Fraction as Rat
import sys,runpy
if not __debug__:
    raise RuntimeError('Assertions are necessary.')
here=Path(__file__).resolve().parent
base=here.parents[1]
sys.path.insert(0,str(base/'verification/methods'))
from Binary import moments
from OnePoint import check_fifth, check_sixth
manifest=base/'verification/manifest.sha256'
pinned=dict((key,digest) for digest,key in (line.split('  ',1) for line in manifest.read_text().splitlines()))
for key in ('verification/methods/Binary.py','checks/binary_overlap.py'):
    assert sha256((base/key).read_bytes()).hexdigest()==pinned[key]
print('Verification manifest',sha256(manifest.read_bytes()).hexdigest())
runpy.run_path(str(here/'Posterior.py'),run_name='__main__')
ctx.prec=240
def row(s):return tuple(map(A,s.split()))
def show(label,*x):print(label,*(y.str(10) for y in x))
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x):return (x/A(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def hazard(x):return phi(x/5)/5/q(x)
def excess(x):return 25*hazard(x)-x
def odds(x,h):return (q(x)/q(x+h)-1).log()
a,c,V,F,psi,delta=row('.04 .08 .000850 6.30 .0213 .0077')
def nsum(x,n=8):
    # reciprocal of the positive Taylor partial sum dominates exp(-x)
    assert x>0
    p=A(1)
    for k in range(n,0,-1):p=1+p*x/k
    return 1/p

def occupation(i):
    if i==5:
        d,L,h,r,p,ell,W,lam,U,chi=row('8.07 9.025 .37 .217 .17 5.70 8.79 .118 .1465 .9967')
        x,X,b0,b1,m0,m1,target=row('31.66 32.52 3.73 4.09 .73 .755 .00475')
        # Same mean-centred trial as the archive. No centered-law adjustment.
        assert d+r*(A('8.99')-L+A('1.26')*A('.24'))-A('4.39')>b0
        assert d+r*(A('9.07')-L-A('1.26')*A('.204'))-A('3.946')<b1
        assert A('8.99')-A('1.34')*A('.204')>L-h and A('9.07')+A('1.34')*A('.24')<L+h
        assert ell>A('4.39')+A('.56')
        Bmax=A('9.07')+A('1.34')*A('.24')
        assert d+r*(Bmax-L)-A('4.39')<A('3.76')
        assert A('9.07')+A('1.34')*(A('4.611')-A('4.15'))<A('9.688')
        assert d-A('4.611')>A('.79')>25/x
        stop,bbar,mbar=row('4.40 3.76 .79')
        assert A('.00824')+a*A('4.39')**2>a*stop**2
        gain=a*((stop-bbar)*(stop+bbar-2*mbar)-2*mbar*mbar*(-stop/mbar).exp())-U
        assert gain>A('.020')
        show('Fourth stop margin',gain)
    else:
        d,L,h,r,p,ell,W,lam,U,chi=row('8.70 12.47 .56 .19 .155 7.54 9.439 .13375 .16465 .9974')
        x,X,b0,b1,m0,m1,target=row('40.09 40.76 4 4.36 .59 .606 .00182')
        # The price displacement decreases in j and increases in T,u.
        assert r*hazard(X)/(1-q(x)/q(T1))<1
        assert d+r*(odds(T0,u0+J1)-L)-J1>b0
        assert d+r*(odds(T1,u1+J0)-L)-J0<b1
        assert L-h<12 and ell>A('4.70')+A('.56')
    assert W-ell<A('3.16') and W<A('9.44')
    assert 25/(X+50/X)>m0 and 25/(x+50/(x+75/x))<m1
    assert b1<2*m0+lam/a
    # Check the strengthened price constants using only the existing anchor.
    f,gd,gl,m,M=moments(d,L)
    if i==5: check_fifth(f,gd,gl)
    else: check_sixth(f,gd,gl)
    eta=A('.75')
    top=d+r*h+1
    assert ell**2>2*(L+h-eta.log())
    assert top/2+(L+h-eta.log())/top+A('.0313')<F
    assert (-V/2).exp()*(1-delta/ell)**2>chi
    trial=f*(h*abs(r*gd+gl)+psi*gl).exp()+A('1e-10')
    assert trial<U
    if i==5:assert r*gd+gl<0
    def lower(t,v):
        return f*t/d*((d*d-t*t)/8+v/2+M/(2*d*d)-(M+2*m*v+v*v)/(2*t*t)).exp()
    for y in (-h,h):
        K=d+r*y+1
        t=K-A('1.2')
        left=ell+r*(y-h)
        v=y-eta.log()
        n=M+2*m*v+v*v
        def ratio(t):return chi*eta*lower(t,v)/(K-t)**2
        slope=1/t-t/4+n/t**3+2/(K-t)
        curve=2/(K-t)**2-1/t**2-A(1)/4-3*n/t**4
        assert 0<left<t<K and n>0 and slope<0 and curve>1 and ratio(left)>ratio(t)
        coeff=ratio(t)*(1-slope**2/2)
        assert coeff>lam
        show('lower quadratic, trial upper',coeff,trial)
    assert W<d-r*h+1 and top<W+A('.37')<10
    assert 2*r/A('.37')>A('.5') and 2/A('.37')>A('2.5')
    assert chi*lower(W,h)/(top-W)**2>A(1)/3 and A('.37')**2/3<A('.047')
    k=A('.47')
    assert (A('.31')-A('.047'))*(2-2*A('.56')**2/3)>k
    alpha=1/(25+1/lam)
    beta=1/(25+1/k+3)
    jump=beta-alpha
    s=(p/(4*jump)).sqrt()
    assert 2*m1<s<b0+1
    # Exp(m) is the worst excess by convex order. Only the two b endpoints remain.
    for b in (b0,b1):
        z=b+1
        def sq(v):return v*v-2*v*m1+2*m1*m1
        val=p/4+alpha*sq(z)-a*sq(b)-U
        val-=2*beta*m1*m1*nsum(z/m1)+2*jump*m1*(s-m1)*nsum((z-s)/m1)
        show('occupation '+str(i)+' at endpoint, gain, slack',b,val,val-target)
        assert val>target
        # The charge uses 1-eta = 1/4. Check both consequences at each endpoint.
        assert p-4*val < (A('.151') if i==5 else A('.14772'))
    assert 4*target/p > (A('.1117') if i==5 else A('.0469'))

def edge(label,data,centre=False):
    # One exact odds formula, also at a proposed departure or unused tie.
    x,C,j,J,P,end=row(data)
    lo,b,cap,Y,beta=row('3.13 .44 1.25 .78 1.14')
    eps,delta,v0=row('.18 .21 .02' if centre else '.03 0 .000425')
    B0,B=odds(x,C+j)-v0,odds(x,C+J)-v0
    r=hazard(x+C+J)/(1-q(x+C+j)/q(x))
    logit=(b/(1-b)).log()
    _,_,_,qJ,qP,_=map(Rat,data.split())
    assert 0<j<J and B0-r*J>beta and r<2 and qJ<=Rat('4.70') and qP<=Rat('.156')
    assert A('2.95')*b*Y>1 and 1-b-(1-b).log()<beta
    assert Y+(beta-logit)/A('2.95')<cap
    assert c*(lo**2*A('2.95')/4-A('.57')*A('4.70'))>2*A('.174')
    if not centre:
        for t in (lo,end):assert t/2+(B-logit)/t<A('6.4')
    else:
        assert A('.0403')*A('4.15')<eps and A('.0403')*A('5.10')<delta
        assert (eps+delta)**2/8<v0
    def U(t):return P+a*t*(2*J-t)
    def H(t):return (t+delta)/2-(B-beta)/(t+delta)
    if end>8:assert U(end)<0 and end>J
    assert H(end)>cap and r*phi(H(end))<c
    assert (lo-eps)**2*Q(cap)>U(lo) and 2*(lo-eps)*Q(cap)>c*(J-lo)
    assert (cap**2+2*(B-beta)).sqrt()>4
    assert 1-(eps+delta)/(4+cap)>A('.90') and A('.90')*4*cap>4
    z=A('2.8')
    t=end.min(z+(z*z+2*(B-beta)).sqrt()-delta)
    k=t-eps
    assert t>lo and H(t)>cap
    G=k*k*Q(H(t))-U(t)
    slope=2*k*Q(H(t))-k*k*phi(H(t))*(1-H(t)/(t+delta))+c*(t-J)
    check=G-(slope.max(0) if H(end)<z else slope)**2/(4*a)
    show(label+' B, slope cap for B, tangent, derivative, margin',B,r,t,slope,check)
    assert check>A({'fourth exit':'.209', 'initial fifth length':'.026',
                    'fifth length':'.0024', 'sixth initial action':'.084',
                    'initial sixth length':'.025', 'sixth length through 48.78':'.020'}[label])

def entry(data):
    x,C,j,start,end=row(data)
    B=odds(x,C+j)-A('.000425')
    def H(t):return t/2-(B-A('1.14'))/t
    assert H(start)>2 and (start-A('.03'))*(H(start))*(1-H(start)/start)>4
    for t in (start,end):
        assert t/2+(B-(A('.44')/A('.56')).log())/t<A('6.4')
    lower=(end-A('.03'))**2*Q(H(end))
    assert lower>(A('.236') if start<7 else A('.221'))>A('.197')>A('.155')+A('.04')*A('.0403')*A('5.10')**2
    show('refined contact, risk lower',end,lower)

print('Entry into 5')
edge('fourth exit','24.10 3.653 3.946 4.39 .025 6.64')
occupation(5)
entry('24.10 3.653 3.946 6.64 7.31')
edge('initial fifth length','31.66 3.44 2.20 3.75 .156 8.80',True)
T0,T1,u0,u1,J0,J1=row('31.883 32.06 3.911 3.947 4.29 4.70')
upper=A('.092')-a*A('.018')*(A('7.68')-A('.76'))**2
assert upper<A('.058') and u0+A('.056')+A('3.75')>A('7.68')
assert (A('.76')/(A('7.68')-A('.76')))**2<A('.013')
show('Upper terminal price',upper)
edge('fifth length','31.883 3.911 3.75 4.29 .058 8.80')
edge('sixth initial action','31.883 3.911 4.29 4.70 .058 7.55')
assert A('27.75')+A('8.054')>A('35.80')
assert A('27.75')+A('8.054')+J0>A('40.09') and 3206+865==4071
assert q(T1)-q(A('40.09'))>A('6.5e-11')
Llo=odds(T0,u0+J0)
Lhi=odds(T1,A('8.65'))
show('Completed fifth log odds',Llo,Lhi)
assert Llo>A('12.024') and Lhi<A('12.820')
# Both the new endpoint law and the weaker previous estimate suffice.
assert A('.084')+a*(J0**2-A('.03866')*((A('8.65')-A('.73'))**2+A('.546')))>A('.72231')
assert A('1.75')*A('.59')**2<1 and A('.528')+A('3.5')*A('.17')>1
assert A('.155')+a*A('3.44')**2<A('.6298')<A('.00824')+a*A('3.946')**2
assert A('.155')+a*A('3.59')**2<A('.67314')
for P,C,D in [row('.025 4.57 8.79'),row('.092 5.10 9.44')]:
    assert C**2/27>P+a*(D-C)**2
print('Entry into 6')
occupation(6)
entry('31.883 3.911 4.29 7.55 8.10')
edge('initial sixth length','40.09 3.59 2.20 4.15 .156 8.80',True)
assert A('35.80')+A('8.10')>A('43.76')
assert A('7.55')-A('.34')>A('6.40')
assert Llo+0>A('11.91')+A('.001') and Lhi+A('.0000014')<A('13.20')
assert A('9.439')+A('.0241')<A('9.50')
assert A('.03854')*25/A('40.09')<A('.0241')
h=A('.0241')
assert 3*h**3<A('.000045') and 9*h**4<A('.0000031')
assert A('.357')*A('.03854')**2<A('.000531')
assert A('.03854')*A('9.50')<A('.367')
print('PASS both occupations, five contact bounds and all three switch comparisons')
