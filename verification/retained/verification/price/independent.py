"""Independent Gaussian computations on the supplied two decimal files.
See README.md for the analytic inputs to this cross-check."""
import json
from pathlib import Path
import os
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
from flint import arb as A,arb_mat as M, arb_poly as Poly,ctx
ctx.prec=256
data=Path(__file__).resolve().parent/'I67/data'
src,vel=[json.loads((data/n).read_text()) for n in ['base.json','motion.json']]
X=list(map(A,src['cuts']))
U=[[A(x) for x in row['coefficients']] for row in src['pieces']]
C=[A(x) for x in vel['cuts']]
V=[[A(x) for x in row] for row in vel['cs']]
def legendre(z,n=19):
    p=[A(1),z]
    for j in range(1,n):p.append(((2*j+1)*z*p[-1]-j*p[-2])/(j+1))
    return p
def ip(v,w):return sum(a*b for a,b in zip(v,w))
def intleg(z,c,p):
    return c[0]*(z+1)+sum(c[j]*(p[j+1]-p[j-1])/(2*j+1) for j in range(1,len(c)))
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def gam(x):return phi(x/5)/5
def Q(x):return (x/A(50).sqrt()).erfc()/2
T=A('48.78')
a=A(1)/25
eta=A('.032');tau=1+eta
rank_margin=2*(tau*tau.log()-eta)/eta**2-A('.975')-A('.008')-a*A('.08')**2
force_factor=tau*A('1.0582')/(A('.03975')*A('.08'))
print('retained',rank_margin.str(18),'force',force_factor.str(18))
assert rank_margin>A('.0062447') and force_factor<A('343.416')
# The coarse action bands and cut tolerances are hypotheses here.
w0=A('44.5947'); R0=A('40.386')
p_min=w0+A('.0176')*(w0-R0-A('.0241'))-A('.0241')+A('4.15')
assert p_min>A('48.7942489')
assert Q(p_min)/(Q(R0)-Q(p_min))<A('2.56e-7')
# Bound the fifth and sixth relative mass errors over the full phase range.
bounds=[X[i]+A(0,A('.000247'))*C[i-10] for i in (14,15)]
t5,t6=bounds
e5=Q(t5.lower()-A('.0227'))-Q(t5.lower())
e6=Q(t6.lower()-A('.016'))-Q(t6.lower())
assert (e5+e6)/(Q(t5.upper())-Q(t6.lower()))<A('.030169')
assert e6/(Q(t6.upper())-Q(T))<A('.026594')
assert abs(C[5])<A('1.335') and abs(C[5])*A('.000247')+A('.0155')<A('.016')
assert abs(X[15]-R0)<A('.0155') and abs(X[15]-A('40.359'))<A('.0155')
# The two slopes in the file are overridden on the exterior rays.
for edge,row in zip((X[0],X[-1]),src['exterior'],strict=True):
    assert row['slope']==0 and abs(A(row['shift']))<abs(edge)+10
assert 0<A('2e-11')<1
assert 300*(Q(A(69))+A('13.8')*phi(A('13.8')))<A('7.36e-39')
print('PASS mass, phase and feasible upper tail margins')

# A second evaluation of the phase functional. The source variable
# on each outer panel is restricted at phase zero before we add velocity.
n=41
gl=[A.legendre_p_root(n,j,weight=True) for j in range(n)]
assert all(-1<z<1 and wt>0 for z,wt in gl)
assert all(x[0]>y[0] for x,y in zip(gl,gl[1:]))
panels=[]
for i in range(3,16):
    l=-T if i==3 else X[i]
    r=T if i==15 else X[i+1]
    v=[c*(-1 if i<9 and j%2==1 else 1) for j,c in enumerate(V[abs(i-9)])]
    jac=(X[i+1]-X[i])/(r-l)
    def calc(z):
        # The primitive in old coordinates may differ by a constant.
        # Subtracting its value at the incident cut cancels that constant.
        old=((l-X[i])+(r-X[i+1])+(r-l)*z)/(X[i+1]-X[i])
        p=legendre(old)
        q=legendre(z)
        return ip(U[i],p),ip(v,q),jac*intleg(old,U[i],p),intleg(z,v,q)
    panels.append((l,r,C[abs(i-9)-(i>9)] if i!=3 else A(0),C[abs(i-9)-(i<9)] if i!=15 else A(0),[(z,wgt,*calc(z)) for z,wgt in gl+[(A(-1),0),(A(1),0)]]))
G=56;H=65
L=2*G
start=-H+A(1)/(3*G)
lattice=[(start+A(i)/G,phi(start+A(i)/G)/G) for i in range(H*L)]
# Reuse the source and refitting majorants of I67 §4. For the
# derivative here the multiplier of phi is bounded by a linear
# function of the distance from s. Integrate that bound on the strip
# and on the two real tails. See README.md.
def nodal_bound():
    e=A('.27')
    tail=A(19)
    assert H-45-A(1)/G>tail
    strip=2/((2*A.pi()*G*e).exp()-1)
    scale=(e*e/2).exp()
    c=225**2+2*45*225
    dj=c*(scale*strip+2*phi(tail)/tail)
    df=(2*225+c*(1+e))*scale*strip+2*phi(tail)*(2*225/tail+c)
    h=A(10)/5**(2*n)
    proj=1500*A('1e11')*13*h
    y=182*proj+2*df
    z=2160*proj+2*A(12).sqrt()*(6*A('1e11')*(A('7e4')+50000)*h+dj)
    d=13*A('4e9')*h
    assert A('1e-9')+y+z+d.sqrt()<A('2e-9')
    return 13*A('7e4')*h+2*dj+345*(d+A('4e-9')*y)+A('31.25')*A('4e-9')*z

def seq(t,a,n):
    x=[a]
    for _ in range(1,n):x.append(x[-1]*t)
    return x
def evaluate(b):
    atoms=[];edges=[]
    for l,r,c,d,points in panels:
        left=l+c*b; right=r+d*b; half=(right-left)/2
        for z,wgt,y0,y1,p0,p1 in points:
            x=left+half*(1+z)
            y=y0+b*y1
            primitive=2*a*(half*(p0+b*p1)-x*x/2)
            if wgt==0: edges.append((x,y,primitive))
            else: atoms.append((x,y,half*wgt*gam(x),primitive,(y/G).exp(),(start*y-y*y/2).exp()))
    # posterior on independent lattice using just two likelihood moments
    mat=M([seq(q,w*f,L) for x,y,w,P,q,f in atoms])
    D=M([seq(q**L,A(1),H) for x,y,w,P,q,f in atoms]).transpose()*mat
    N=M([seq(q**L,y,H) for x,y,w,P,q,f in atoms]).transpose()*mat
    arr=[[] for _ in range(4)]
    for k,(t,m) in enumerate(lattice):
        i,j=divmod(k,L)
        assert D[i,j]>0
        g=N[i,j]/D[i,j]
        for row,e in zip(arr,[g,g*g,t*g,t*g*g]):row.append(m*e)
    cols=list(map(Poly,arr))
    J=A(0); force=A(0); rank=A(0)
    for i in range(13):
        mass=A(0); price=A(0)
        for x,y,w,P,q,f in atoms[i*n:(i+1)*n]:
            g,g2,yg,yg2=[col(q)*f for col in cols]
            # Translate the Gaussian density, leaving g fixed.
            cost=a*(y-x)*(y-x)+y*y-2*y*g+g2
            derivative=2*(a*(y-x)+y-g)+yg2-y*g2-2*y*(yg-y*g)
            J+=w*cost
            force+=w*derivative*derivative
            mass+=w
            price+=w*(cost+P)
        if i:
            t,y,z=edges[2*i]
            jump=y-edges[2*i-1][1]
            assert jump>6
            rank+=(prev-price/mass+z)**2*gam(t)/(a*jump)
        prev=price/mass-edges[2*i+1][2]
    v=J-345*force-A('31.25')*rank
    print('b',b.str(9),'J',J.str(42),'F2',force.str(13),'R2',rank.str(13),'net',v.str(42),flush=True)
    assert force<A('1e-18') and rank<A('1e-18')
    return v
B=A('.000247');m=10;err=A('1e-31')
delta=nodal_bound()
print('alternate nodal allowance',delta.str(15))
assert delta<err
c=evaluate(A(0))
assert c-err>A('.16692231009554064768247581')
theta=[(2*j+1)*A.pi()/(2*m) for j in range(m)]
vals=[evaluate(B*(t/2).cos()) for t in theta]
coeff=[2*ip(vals,[(k*t).cos() for t in theta])/m for k in range(1,m)]
R=A(128)**2
modes=sum(j*j*abs(x) for j,x in enumerate(coeff[1:],2))
alias=4*A('1e13')*m*m/R**m/(1-(1+A(1)/m)**2/R)
slope=2*(coeff[0]-modes-2*err*m**3/3-alias)/B**2
print('slope lower',slope)
assert slope>A('1.08458e-7')
