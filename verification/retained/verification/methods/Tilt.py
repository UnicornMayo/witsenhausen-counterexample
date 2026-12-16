"""The original mask and both tails. Only scalar displacement coefficients need signs."""
from math import comb
from flint import arb as A, arb_poly as P, fmpq as F, fmpq_poly as QP, ctx
assert __debug__
ctx.prec=192
one=A(1)
a=A('2.2')
h=A('.36')
def phi(y):return (-y*y/2).exp()/(2*A.pi()).sqrt()
def Q(y):return (y/A(2).sqrt()).erfc()/2
def hermite(y):
    H=[1,y]
    for n in range(2,6):H.append((y*H[-1]-H[-2])/n)
    return H

def center():
    # For the rational polynomial only, encode d^i y^j as power 13*i+j.
    # Its maximum y degree is 12.
    y=QP([0,1])
    d=y**13
    D=sum(b*d**k for k,b in enumerate(hermite(y)))
    C=F(9,10)-F(4,5)*d*d
    p=d*y
    X=D-1
    Y=D-p-F(1,10)*(1+3*d*d)
    G=C*(2*p*X-p*p*Y)+(X-p*Y)**2
    assert G.degree()<=13*12+12
    m=[one-2*Q(a),A(0)]
    for j in range(2,13):
        m.append((j-1)*m[-2]-2*phi(a)*a**(j-1) if j%2==0 else A(0))
    g=[sum(A(G[13*i+j])*m[j] for j in range(13)) for i in range(13)]
    assert g[0]==0 and all(v==0 for v in g[1::2])
    rest=sum(abs(g[i])*h**(i-6) for i in range(6,13,2))
    assert g[2]<A('.8162') and g[4]<A('-.92') and rest<A('.60')
    # The quadratic is convex in D. Bound its derivative at the true D.
    assert h*a+h*h/2<A('.9') and h*a<A('.8')
    assert A('.8').exp()<A('2.25')
    assert all(v.exp()-1-v<A('.5') for v in (A('.8'),A('-.9')))
    assert 3+2*2*(A('1.25')+A('1.5'))<16
    assert (h*h).exp()/720<one/625
    assert A('.8162')<A('.907')*A('.9')
    assert A('-.92')+(A('.60')+16*one/25)*h*h<-A('.907')*A('.8')
    print('Central coefficients at 2 and 4, scaled absolute tail from 6',*[v.str(11) for v in (g[2],g[4],rest)])

def bands():
    t=list(map(A,['2.2','2.5','2.7','2.9','3']))
    for b,c,rho in zip(t,t[1:]+[None],['.45','.85','.97','.99','1'],strict=True):
        yield b,c,A(rho)

def shape(delta,r):
    assert (a-r)**2>3
    cost=A(0)
    for b,c,rho in bands():
        assert (b*b-1)/2>delta*rho
        assert (-b*r-r*r/2).exp()+b*r-(1+delta*r*r)*rho>(1-rho)/2
        if c is not None:
            cost+=phi(b)*(c-b)**3*(2+(2*c*r-r*r).exp())/(12*(1-rho))
    print('Total covariance error coefficient',cost.str(11))
    assert cost<A('.005')

def bern(p,l,r,n=20):
    q=p(P([l,r-l]))
    assert q.degree()<=6
    return [sum(q[j]*comb(i,j)/comb(n,j) for j in range(min(i,q.degree())+1))
            for i in range(n+1)]

def check(delta,l,r,required):
    l,r=A(l),A(r)
    shape(delta,r)
    d=P([0,1])
    T=(A('.0205')+A('2.3')*d*d if delta==3 else A('.77')*d-A('.072'))
    budget=bern(T-A('.912')*d*d,l,r)
    for b,c,rho in bands():
        mass=Q(b)-(Q(c) if c is not None else 0)
        def boundary(y):
            if y is None:return [A(0)]*5
            return [phi(y)*a/(i+1) for i,a in enumerate(hermite(y)[:5])]
        e=[x-y for x,y in zip(boundary(b),boundary(c))]
        eps=mass.sqrt()/25*d**6
        for s in [-1,1]:
            X2=sum(e[j-1]*(s*d)**j for j in range(2,6))
            X=s*d*e[0]+X2
            top=s*X+eps
            bot=(1-rho)*mass-delta*rho*mass*d*d+X2-eps
            if c is None:
                # The constant and linear terms of the exact denominator vanish.
                assert top[0]==bot[0]==bot[1]==0
                top=P(top.coeffs()[1:])
                bot=P(bot.coeffs()[2:])
            u,v=bern(top,l,r),bern(bot,l,r)
            assert all(y>0 for y in v)
            budget=[t-x*x/y for t,x,y in zip(budget,u,v)]
    assert len(budget)==21 and all(v>A(required) for v in budget)
    print('delta',delta,'least of 21 scalar coefficients',min(budget).str(11),'>',required)

if __name__=='__main__':
    center()
    check(3,'0','.25','.00150')
    check(2,'.25','.36','.0131')
    print('PASS entire displacement intervals, original mask bands, both complete tails')
