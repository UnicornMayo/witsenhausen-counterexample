"""Alternative certificate using the actual pair integrals in I67 §3.

The observation lattice bounds apply to every exact pair before interval
evaluation. The phase, panel, mass and moment enclosures are shared inputs.
See Review.md for the strip and discretization estimates.
"""
from fractions import Fraction
from verify_stability import A,one,ctx,constants,data,crossing,phi,hermite_budget,matrix

GRID=25
CUT=9
TOL=A('3e-8')

def quadrature_error():
    strip=one/4
    r=A('.35')
    # Both posterior supports fit in one interval with this diameter.
    assert (strip*(A('8.8')+2*r)/2).cos()>one/3
    assert A('5.85')+r+strip+A('1.4')<8 and A('1.4')**4>3
    # Rotate about the support midpoint. The three integral numerators
    # cost 9*T^3, 108*T^2 and 3*exp(.0025)*T^8 after division.
    pref=(strip**2/2+r*A('5.85')).exp()
    assert pref*max(A(9)/8**5,A(108)/8**6,3*(one/400).exp())<30
    assert A('1.8')-r>1
    tail=(CUT/A(2).sqrt()).erfc()/2
    error=2*30*8**8*(2*A.pi()).sqrt()*(tail+1/((2*A.pi()*strip*GRID).exp()-1))
    assert error<A('2.254e-8')<TOL
    print('uniform integral error',error.str(10))

def factors(panel,x,orientation):
    # Real Hermite factors are Taylor-expanded only in the unknown signal.
    # A remainder bound uses the entire centered support, on every node.
    v=panel.var[0]
    b=panel.m3[0]*orientation
    f=panel.m4[0]
    H=panel.H
    p=[one,x]
    for j in range(1,6):
        p.append(x*p[-1]-j*p[-2])
    W=x+A(0,H)
    q=[one,W]
    for j in range(1,7):
        q.append(W*q[-1]-j*q[-2])
    tail=f.upper()*H*(abs(x).upper()*H).exp()/120
    ans=[p[j]+(v/2)*p[j+2]+(b/6)*p[j+3]+(f/24)*p[j+4]
         +A(0,(tail*abs(q[j+5])).upper()) for j in (0,1,2)]
    ans[0]=ans[0].max((-v/2).exp())
    return (*ans,[p[j]**2 for j in (2,3,4)])

def charges(s,t):
    d,a,b=crossing(s,t)
    assert abs(d)<A('8.8') and all(A('1.8')<x<A('5.85') for x in (a,b))
    assert all(x.H<A('.35') and x.var[0]<A('.005') for x in (s,t))
    M=[A(0)]*2
    E=A(0)
    L=[[A(0)]*3 for i in (0,1)]
    for i,(l,r,x,y) in enumerate([(s,t,a,b),(t,s,b,a)]):
        for step in range(i,CUT*GRID+1):
            h=A(step)/GRID
            weight=(-x*h-h*h/2).exp()
            u=(-d*h).exp()
            f,p,q,F=factors(l,x+h,1-2*i)
            g,v,w,G=factors(r,y-h,2*i-1)
            den=g+u*f
            assert den>0
            kernel=(p*w+q*v)/2
            gain=p*g+f*v
            M[i]+=weight*kernel*(u*f)/den**2
            M[1-i]+=weight*kernel*g/den**2
            E+=weight*u*(gain/den)**2/den
            for j in range(3):
                L[i][j]+=weight*g/den*F[j]
                L[1-i][j]+=weight*f/den*G[j]
    def finish(x):
        return x/GRID+A(0,TOL)
    fees=list(map(finish,M+[E]))
    assert all(x>A('6.55') for x in fees[:2]) and fees[2]>A('2.534')
    H=[[finish(z)*phi(x)*(d.upper()+other.H)**2 for z in row]
       for row,x,other in zip(L,(a,b),(t,s),strict=True)]
    return fees,H

def main():
    constants()
    ctx.prec=160
    quadrature_error()
    panels=data['panels']
    G=[[A(0)]*3 for s in panels]
    allfees=[]
    for i,(s,t) in enumerate(zip(panels,panels[1:])):
        fees,herm=charges(s,t)
        print('edge',i+1,' '.join(x.lower().str(8)+'..'+x.upper().str(8) for x in fees))
        allfees.append(fees)
        for j in (0,1):
            for k in range(3):
                G[i+j][k]+=herm[j][k].upper()
    ctx.prec=384
    assert hermite_budget(panels,G)<A('.065341')
    # The common candidate matrix must pass by this independent route.
    assert matrix(allfees)>Fraction('.03225578')
    print('PASS direct adjacent integrals and rational matrix elimination')
if __name__=='__main__':main()

