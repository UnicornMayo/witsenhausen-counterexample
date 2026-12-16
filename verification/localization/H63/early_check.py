"""Directed independent height, kernel and gain checks for 3479729.
Usage: python -B early_check.py /path/to/retained
Requires python-flint 0.9.0. No edits to the supplied code or data.
"""
import fcntl, os, sys, hashlib
from pathlib import Path
from math import comb
from flint import arb as A, ctx
assert __debug__ and len(sys.argv)==2
root = Path(sys.argv[1]).resolve()
lock = (root/'checks/run.py').open("rb")
fcntl.flock(lock,fcntl.LOCK_EX)
os.environ['WITS_SHARED_SLOT_FD']=str(lock.fileno())
for file in ['checks/SuccessorEarly.py','checks/binary_overlap.py']:
    digest=hashlib.sha256((root/file).read_bytes()).hexdigest()
    assert digest+'  '+file in (root/'verification/manifest.sha256').read_text().splitlines()
sys.path.insert(0,str(root/'checks'))
import SuccessorEarly as S
ctx.prec=224
pi=A.pi()
Q=lambda t:(t/(A(2).sqrt()*5)).erfc()/2
m=lambda t:5*(-t*t/50).exp()/((2*pi).sqrt()*Q(t))-t
odds=lambda y,r,c:(Q(y-c)/Q(y+r)-1).log()
def K(l):return A('6.355')+A('.312')*(l-A('4.5'))-A('.014')*(l-A('4.5'))**2
def prop(s,l):return A('6.94')+(s-4)/5+A('.24')*(l-A('4.5'))-(l-A('4.5'))**2/200+(s-4-(l-A('4.5'))/4)**2/50
# Integral of exp(-(L+u)^2/(2s^2))/(2 cosh(u/2)) times (L+u)^j.
# Strip half-height 2.8, mesh .5. Strip L1 <= M_j for each edge.
b=A('2.8')
for j,M in [(0,30),(2,2000)]:
    factor=1 if j==0 else 2*9**2/ A(1).exp()+b*b
    assert factor*pi/(b/2).cos()*(b*b/50).exp()<M
    # two geometric tails of the lattice with |u|>64
    assert 2*M/((4*pi*b).exp()-1)+factor*(-A('32.25')).exp()/(1-(-A('.25')).exp())<A('1e-10')
mesh=[(A(i)/2,1/(4*(A(i)/4).cosh())) for i in range(-128,129)]
def direct(s,l):
    assert 5<s<9
    r=h=A(0)
    for u,w in mesh:
        t=(u+l)**2;g=w*(-t/(2*s*s)).exp()
        r+=g;h+=t*g
    r+=A(0,'1e-10');h+=A(0,'1e-10')
    return (s*(l/2-s*s/8).exp()/(2*pi).sqrt()*r, s/4-1/s-h/r/(s**3))
# Over each odds interval K is increasing. Joint log concavity covers whole rectangle.
heights=[]
for i in range(728):
    lo=A(125+i)/100;hi=lo+A('.01')
    for s in (K(lo),K(hi)):
        for l in (lo,hi):
            heights.append((A('.984')*direct(s,l)[0]).lower())
assert min(heights)>A('.3446')
print("Independent full-interval rectangle height",min(heights).str(13),flush=True)
# Independent recombination. Read only the supplied univariate lower ordinates.
# Use separate rows in k and direct Lagrange expansion at u=0,1/2,1.
raw=[]
orig=S.triple
def record(g,c,l):
    if l==0:raw.append(g)
    return orig(g,c,l)
S.triple=record
def poly(G,dr,Y,y,od,k,C,du,u,v,theta):
    # u is the radius weight, v the fraction from high to low center
    bias=((1-u)*((1-v)*od[k][0]+v*od[k][1])+u*((1-v)*od[k+1][0]+v*od[k+1][1]))
    total=A(0)
    for a,weight in ((k,1-u),(k+1,u)):
        dm=m(y+A('2.75')+dr*a)-m(Y+A('2.75')+dr*a)
        for i,wt in ((0,1-theta),(1,theta)):
            def term(j):
                low,high=G[a][i][j]
                assert low>=high or low==high or low.overlaps(high)
                return [low,high][lbl]
            ll=[]
            for lbl in [0,1]:
                p,q=term(0),term(1)
                r=p.min((p+q)/2-C*(dm**2)/4)
                ll.append(p*(1-v)**2+2*r*v*(1-v)+q.min(r)*v**2)
            total+=weight*wt*(bias*ll[0]+(1-bias)*ll[1])
    return total-C/2*(du**2*u*(1-u)+A('.256')**2*theta*(1-theta))
def bern2(g):
    a,b,c=g
    return [a,2*b-(a+c)/2,c]
def bern3(g):
    a,b,c,d=g
    x=27*b-8*a-d;y=27*c-a-8*d
    return [a,(2*x-y)/18,(2*y-x)/18,d]
def verify(G,dr,Y,y,od,C,du):
    result=[]
    # Convert via rational evaluation, then subdivide u instead of solving for the vertex.
    for k in range(2):
        vals=[[[poly(G,dr,Y,y,od,k,C,du,A(i)/2,A(j)/3,A(t)/2)
                for t in range(3)] for j in range(4)] for i in range(3)]
        B=[[bern3([bern2(row)[t] for row in col]) for col in vals] for t in range(3)]
        for t in range(3):
            for j in range(4):
                a,b,c=bern2([col[j] for col in B[t]])
                for d in range(64):
                    x=A(d)/64;z=x+A(1)/64
                    for p,q in ((x,x),(x,z),(z,z)):
                        result.append((a*(1-p)*(1-q)+b*(p+q-2*p*q)+c*p*q).lower())
    return min(result)
for row,vals in enumerate(["7.50 15.20 4.15 .035 .00131 .00432","15.20 23.30 4.40 .030 .00099 .00401"]):
    y,Y,R,C,goal1,goal2=map(A,vals.split())
    dr=(R-A("2.75"))/2
    lo=odds(y,A('2.75'),A('2.08'));hi=odds(Y,R,A('4.36'))
    lo-=A('.386')**2*((A('3.416')+A('.19')*lo)**2+1)/8
    F=lambda x,r:(Q(x-A('4.36'))/Q(x+r)).log()
    od=[[(F(Y,R)-F(x,A('2.75')+dr*k))/(hi-lo) for x in [Y,y]] for k in range(3)]
    du=(Y+R+m(Y+R))*m(Y+R)/25*dr
    raw.clear()
    S.test(row,2)
    assert len(raw)==12
    for j,goal in enumerate([goal1,goal2]):
        G=[[[[a.lower(),b.lower()] for a,b in raw[k*4+i*2+j]] for i in range(2)] for k in range(3)]
        v=verify(G,dr,Y,y,od,C,du)
        print('Independent recombination',row+1,['occupation','spacing'][j],v.str(13))
        assert v>goal
    count=0
    for k in range(3):
        r=A('2.75')+dr*k
        for offset in (A('-.055'),A('.201')):
            for x in (Y,y):
                s=r+offset+m(x+r)
                L=S.var(lo,hi)
                f,kap=S.harmonic(S.proposal(s,L),L)
                for i in range(5):
                    h=A(i)/4; l=lo+(hi-lo)*h
                    for j,p in enumerate((f,kap)):
                        v=sum(c*comb(16,a)*(h**a)*((1-h)**(16-a)) for a,c in enumerate(p.bern()))
                        w=direct(prop(s,l),l)[j]
                        assert v.overlaps(w) and (v-w).abs_upper()<A('.00005')
                    count+=1
    print('Independent lattice consistency checks on trial f and k',count)
print('PASS independent height and recombination, sampled trial checks')

# After geometric attachment only, bound the whole-component fraction.
fraction = 1-(-(A('2.08')*A('10.25')+A('2.08')**2/2)/25).exp()
required = 1-(-A('.90')).exp()+A('.00115')/A('.17')
print('Attached fraction floor, old formula ceiling',fraction.str(13),required.str(13))
assert fraction>A('.609')>A('.601')>required
