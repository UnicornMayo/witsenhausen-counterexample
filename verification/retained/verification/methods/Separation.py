"""Separated curvature from Supplement I, Section 6, by shifted Gaussian moments.

All signed cuts use the ordered path reciprocal. Slope bounds use endpoints only.
"""
from flint import arb as A,ctx
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'checks'))
from binary_overlap import coef,den,interval
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=192
def n(x): return A(str(x)) if not isinstance(x,A) else x
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x): return (x/A(2).sqrt()).erfc()/2
def show(x):return x.str(10)
B=n(1.72)
def Y(k,x):return k/(1+(k*(B-x)).exp())
def lowvertex():
    e=n(.27)
    for J,x,W,G in [(2/n(1.2),n(1.2),n(1.2),n(3.9)),(n(2.4),n(1.5),n(.55),n(4.52))]:
        assert J**2*Q(x)>e and W<J and J+W<G
    p=n(1.82)
    k=n(3.90)
    assert Y(k,p)>2/p+n(1.20) and Y(k,p)>2*p/(p*p-1)+n(.55)
    u=n(1.2)+(e/Q(n(1))).sqrt()
    assert u<k and 2*phi(n(0))*u*(-k).exp()/(k-u)<n(.035)
    I=k*sum(a*(i*k*B+(i*k)**2/2).exp()*Q(p+i*k) for i,a in enumerate(coef))/den
    lb=Q(p)/(1+2*Q(p))*(I/Q(p)-n(.035))**2
    R=1-Q(n(1))
    h=(e/R).sqrt()+phi(n(0))*(k*(1-B)).exp()/R
    assert I/Q(p)>n(3.18) and lb>n(.318) and h<n(.60)
    print('uniform localization, tail mean, error floor, shift cap',show(I/Q(p)),show(lb),show(h))
def P(k,d,X,z):
    return (k-2*d)*(z*z-X)-z*(z*z+2-X)
def cut(k,W,d,X):
    # Integrate the cubic with its true coefficients. Split only at 1 and B.
    c=n(2.70 if X else 1.75)
    def part(l,r,u,left):
        def moment(t):
            m0=interval(l-t,r-t)
            x,y=phi(l-t),phi(r-t)
            m1=t*m0+x-y
            m2=t*m1+m0+l*x-r*y
            m3=t*m2+2*m1+l*l*x-r*r*y
            return (t*t/2-t*B).exp()*((k-2*u)*(m2-X*m0)-m3-(2-X)*m1)
        return k*sum(a*moment(k*(i+1 if left else -i)) for i,a in enumerate(coef))/(den-1)
    v=part(B,c,d,False)
    if X:
        v+=part(n(0),n(1),-W,True)+part(n(1),B,d,True)-phi(n(0))*Y(k,n(0))
    else:
        v+=part(n(0),B,d,True)
    return v-n(.00008)

def debit(k,W,X):
    z=k*(-k*B).exp()
    return W*z*(-2*k/W).exp()+X*phi(n(0))*z*(z/2+2*W)/k
def broad(K):
    k=n(K); W=n(1.2)
    d=n(.20 if K==3.9 else .60)
    z=n(1.75)
    low=cut(k,W,d,0)
    print('broad',K,'cut',show(low))
    assert low>n(.00487) and P(k,d,0,z)>0
    def tail(u):
        A1=k-2*u
        if K==3.9 and u>n(.50):
            assert A1**2<8
            y=cut(k,W,u,0)+k*(A1*Q(z)+(A1*z-z*z-4)*phi(z))
            assert y>n('-.402')
            print('  all negative',show(y))
            return y
        assert P(k,u,0,z)>0
        r=(A1+(A1**2-8).sqrt())/2
        return k*(A1*Q(r)-2*phi(r))
    o,m,h=map(n,(0,.20,.60))
    f,g,j=(tail(x)-debit(k,W,0) for x in (o,m,h))
    def floor(l,r,y,t):
        slope=(t-y)/(r-l)
        return y-slope*l-slope**2/n(3.16)
    v=floor(o,m,f,g).min(floor(m,h,g,j))
    print('broad',K,'signed endpoints',list(map(show,(f,g,j))),'one, both',show(v),show(v+f))
    assert v<0 and f<0
    return -v-f

def narrow(K,w,z0,z1):
    W,k=n(w),n(K)
    low=cut(k,W,W,1)
    print('thin',K,w,'cut',show(low))
    assert low>n(.00487) and P(k,W,1,n(2.70))>0
    vals=[]
    for d,z in [(n(0),n(z0)),(W,n(z1))]:
        assert z>n(2.7) and P(k,d,1,z)>0
        vals.append(k*(z*z-3)/(z*z-1)*phi(z)+debit(k,W,1))
    print('thin',K,w,'debits',list(map(show,vals)),'sum',show(sum(vals)))
    return sum(vals)

def checks():
    lowvertex()
    assert 10*n(5.27)/(den-1)<n(.00008)
    assert broad(3.9)<n(.124)
    assert broad(4.1)<n(.00683)
    assert broad(5.27)<n(.000031)
    assert narrow(4.52,.45,3.983,2.801)<n(.028)
    assert narrow(4.52,.35,3.983,3.099)<n(.0123)
    assert narrow(4.72,.40,4.217,3.236)<n(.0085)
    assert narrow(4.72,.37,4.217,3.316)<n(.0066)
    assert narrow(5.27,.55,4.838,3.559)<n(.0033)
    print("PASS one- and two-sided separated comparisons")

def width(G,H,W,goal):
    h,w,L=map(n,(H,W,goal))
    C=n(.15 if G==3.9 else .007)
    T=n(.08)*h
    # First x = H sup S' < W0, then x < .50 by concavity.
    def crude(x):return x*(n(1.81)-C-x*x+x**4/8)-T
    m=n(.50)
    assert crude(w)>0 and crude(m)>0 and m<w
    x=h*L
    assert x<m
    def refined(x,c):
        v=x*x*(7*x*x/8).exp()/12
        D=(4+2*x*x)*v-8*v*v
        b=x*(n(2.08)-c-D)-T
        assert b>n(.00020)
        return b
    margins=[]
    if G==4.72:
        assert x<n(.37)
        margins+=[refined(x,n(.0066)),refined(n(.37),n(.0085))]
        x=n(.40)
    if G==4.52:
        assert x<n(.35)
        margins.append(refined(x,n(.0123)))
        x=n(.35)
    if G>=4.52:
        margins.append(refined(x,n(.028)))
        x=n(.45)
    margins.append(refined(x,n(.27)+C))
    print('slope',W,G,H,goal,'crude',show(crude(w)),show(crude(m)),'refined',list(map(show,margins)))

if __name__=='__main__':
    checks()
    m=n(.5)
    v=m*m*(7*m*m/8).exp()/12
    assert v<n(.03) and v*(2/m+7*m/4)<n(.2)
    assert (4+6*m*m)*n(.03)+(4+2*m*m)*m*n(.2)<n(.62)
    for row in [(3.9,8.4,.85,.053),(4.1,9.3,1.2,.053),(4.1,8.4,1.2,.04619),
        (4.52,8.68,1.2,.039573),(4.72,9.30,1.2,.039609)]:
        width(*row)
    print('PASS direct slope exclusions')

def lower_secants():
    a=n(.04); H=n(.17); E=n(.205); R=n(.20)
    # Independent Gaussian ray bounds using exact ball evaluation of tails.
    for L,h in [(.04619,4.19),(.039675,4.40),(.04240,4.61)]:
        L,h=map(n,(L,h))
        assert L*h<R and H+a*L*h*h/(1+L)<E
    B=n(3.30); d=n(7.88).sqrt()
    assert 1+(1+H/a).sqrt()<B and B<2*d
    def bound(u,r,ratio):
        C,t=map(n,(u,r))
        assert (2*d+C-B-R)>0 and (u==.20 or C>R)
        assert (2*d+C-B-R)*(d+C)*(1+((d+C)**2-(d+R)**2)/2).exp()>ratio
        assert t>d and (t*t-d*d)*(2*t+C)<4*t
        return ((12+C*C)*t+8*C)*phi(t)+(12-4*t*t+C*C*(1-t*t))*Q(t)
    plus=bound(.20,3.125,5/phi(n(.2))/2)
    for M,C,r,target in [(24,2.6,3.04,.0210),(32,4,3,.0205)]:
        minus=bound(C,r,5/phi(A(M)/5))
        K=2+(d*d-1)*E+8*phi(d)**2/(d*d-1)+plus+minus
        L=2*a/(2*a+K)
        print('lower secant, modulus, upper curvature, lower derivative',M,show(K),show(L))
        assert L>n(target)
    print('PASS lower slopes')
def interface():
    # These rational checks concern products with stated decimal inputs only.
    from fractions import Fraction as F
    def q(x):return F(str(x))
    assert q(2)*q(.59)<q(1.20) and q(2)*q(4.19)<q(8.68)
    assert (1-q(.132))*q(5.70)>q(4.947)>q(4.52)
    assert q(5.70)-q(.039573)*q(4.19)>q(5.534)
    assert (1-q(.039573))*q(5.70)-(q(.132)-q(.039573))*q(4.19)>q(5.08)
    for idx,c,R,L,t,u,G,H,Z in [
        ('A',4.19,4,.100,4.30,4.53,3.90,8.40,4.10),
        ('B',4.19,4.15,.110,4.59,4.75,4.10,8.68,4.52),
        ('C',4.36,4.15,.135,4.67,4.78,4.10,8.68,4.52),
        ('D',4.61,4.40,.135,4.96,4.96,4.10,9.30,4.72)]:
        c,R,L,t,u,G,H,Z=map(q,(c,R,L,t,u,G,H,Z))
        assert c+R<=H
        w=min(q(.59),L*c)+min(q(.59),L*R)
        assert w<=q(.85 if idx=='A' else 1.20)
        assert t-min(q(.59),L*R)>=G and u-q(.053)*R>Z
        J=q(.04619 if idx=='A' else .039675)
        assert J*c<q(.201) and J*(R+c)<q(.386)
    assert q(5.10)-q(.04619)*4>q(4.52)
    assert q(5.10)-q(.039675)*q(4.15)>q(4.92)
    assert q(5.45)-q(.039675)*q(4.40)>q(5.27)
    assert q(.039609)*q(9.01)<q(.357)
    # H63/early63/upper.py transfer at the shorter intervals.
    assert q(4.94)>q(4.52)
    for row in ('.43 4 .10 4.30 4.53 .85 3.90 4.10',
                '.59 4.15 .11 4.59 4.75 1.20 4.10 4.52',
                '.59 4.15 .135 4.67 4.78 1.20 4.10 4.52'):
        i,r,l,t0,t1,w,g,h=map(q,row.split())
        assert i+r*l<=w and r+q(4.19)<q(8.40)
        assert t0-l*r>=g and t1-q(.053)*r>=h
    assert q(5.10)-q(.039573)*q(4.15)>q(4.92)
    assert q(2.0767)>q(2.07484) and q(.0033)<q(.005)
    print('PASS stated incoming, preliminary and terminal handoffs')
if __name__=='__main__':
    lower_secants()
    interface()
