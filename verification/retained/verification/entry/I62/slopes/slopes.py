"""Endpoint and tail proof of separated slopes. Independent, 192-bit, no tables."""
from os import environ
from flint import arb as A,ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=192
def n(x): return A(str(x)) if not isinstance(x,A) else x
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x): return (x/A(2).sqrt()).erfc()/2
def show(x):return x.str(10)
def moment(x):
    p,q=phi(x),Q(x)
    return [q,p,x*p+q,(x*x+2)*p,(x*x+3)*x*p+3*q]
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
    I=Y(k,p)*Q(p)
    for j in range(6):
        x=p+A(j)/5
        I+=(Y(k,x+A(1)/5)-Y(k,x))*Q(x+A(1)/5)
    lb=Q(p)/(1+2*Q(p))*(I/Q(p)-n(.035))**2
    R=1-Q(n(1))
    h=(e/R).sqrt()+phi(n(0))*(k*(1-B)).exp()/R
    assert I/Q(p)>n(2.98) and lb>n(.279) and h<n(.60)
    print('uniform localization, tail mean, error floor, shift cap',show(I/Q(p)),show(lb),show(h))
def P(k,d,X,z):
    return (k-2*d)*(z*z-X)-z*(z*z+2-X)
def near(k,W,d,X,q): # integral on [0,q/40] including negative atom, interpolation error
    val=-X*phi(n(0))*Y(k,n(0))
    for j in range(2*q):
        x,z=A(j)/80,A(j+1)/80
        b=80*(Y(k,z)-Y(k,x));a=Y(k,x)-b*x
        c=k+(2*W if X and j<80 else -2*d)
        M=[u-v for u,v in zip(moment(x),moment(z))]
        val+=sum(f*(a*M[j]+b*M[j+1]) for j,f in enumerate([-X*c,X-2,c,-1]))
    return val-(k**3/(6*A(3).sqrt()))*A(10)/(8*80*80)
def debit(k,W,X):
    z=k*(-k*B).exp()
    return W*z*(-2*k/W).exp()+X*phi(n(0))*z*(z/2+2*W)/k
def broad(K,L):
    k=n(K); W=n(1.2)
    d,q=(n(.40),86) if K==3.9 else (n(.60),70)
    low=near(k,W,d,0,q)
    print('broad, cut, signed lower',K,q,show(low))
    assert P(k,d,0,A(q)/40)>0 and low>0
    def tail(u):
        if u>d:
            assert K==3.9 and (k-2*u)**2<8
            z=n(4.5)
            m=moment(z)
            y=near(k,W,u,0,180)+k*((k-2*u)*m[2]-m[3]-2*m[1])
            print('  all negative',show(y))
            return y
        A1=k-2*u
        r=(A1+(A1**2-8).sqrt())/2
        return k*(A1*Q(r)-2*phi(r))
    vals=[]
    for x in L:
        u=n(x)
        vals.append(tail(u)-debit(k,W,0)+n(.79)*u**2)
    assert L[0]==0 and L[-1]==.60
    lows=[vals[j].min(vals[j+1])-n(.79)*(n(L[j+1])-n(L[j]))**2/4 for j in range(len(L)-1)]
    v=lows[0]
    for x in lows:v=v.min(x)
    print('  endpoints',list(map(show,vals)),'one, both',show(v),show(v+vals[0]))
    assert v<0 and vals[0]<0
    return -v-vals[0]
def narrow(K,w,z0,z1):
    W,k=n(w),n(K)
    low=near(k,W,W,1,108)
    assert P(k,W,1,n(2.7))>0 and low>0
    vals=[]
    for d,z in [(n(0),n(z0)),(W,n(z1))]:
        assert z>n(2.7) and P(k,d,1,z)>0
        vals.append(k*(z*z-3)/(z*z-1)*phi(z)+debit(k,W,1))
    print('thin',K,w,'signed lower',show(low),'debits',list(map(show,vals)),'sum',show(sum(vals)))
    return sum(vals)
def checks():
    lowvertex()
    assert broad(3.9,[0,.4,.6])<n(.15)
    assert broad(4.1,[0,.05,.1,.2,.4,.6])<n(.007)
    assert broad(5.27,[i/20 for i in range(13)])<n(.001)
    assert narrow(4.52,.45,3.983,2.801)<n(.028)
    assert narrow(4.52,.35,3.983,3.099)<n(.0123)
    assert narrow(4.72,.40,4.217,3.236)<n(.0085)
    assert narrow(4.72,.37,4.217,3.316)<n(.0066)
    assert narrow(5.27,.55,4.838,3.559)<n(.0033)
    print("PASS one- and two-sided separated comparisons")
def width(G,H,W,goal):
    g,h,w=map(n,(G,H,W)); C=n(.15 if G==3.9 else .007)
    for j in range(16):
        assert W<=1.20
        c=2-w*w+w**4/8-n(.27)-C
        if j:
            V=w*w/12
            v=(V*(w*w-3*V/2).exp()).min(w*w/4)
            assert V<n(.666)
            c0=2-(4+2*w*w)*v+8*v*v
            c=c.max(c0-n(.27)-C)
            if G>=4.52 and w<n(.45):
                C1=n(.028)
                if w<n(.35):C1=n(.0123)
                if G>=4.72 and w<n(.4):C1=n(.0085)
                if G>=4.72 and w<n(.37):C1=n(.0066)
                c=c.max(c0-C1)
        assert c>0
        L=n(.08)/(n(.08)+c)
        if L<n(goal):break
        assert L*h<w
        w=L*h
    print('slope',W,G,H,goal,j+1,show(L))
    assert L<n(goal)
if __name__=='__main__':
    checks()
    for row in [(3.9,8.4,.85,.053),(4.1,9.3,1.2,.053),(4.1,8.4,1.2,.04619),
        (4.52,8.68,1.2,.039573),(4.72,9.30,1.2,.039609)]:
        width(*row)
    print('PASS width and derivative implications')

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
    print('PASS stated incoming, preliminary and terminal handoffs')
if __name__=='__main__':
    lower_secants()
    interface()
