"""Full-lattice collocation for the thirteen-group comparison."""
import os
from flint import arb as A,arb_mat as M,arb_poly as P,fmpq_poly as R,fmpq as Q,ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
ctx.prec=222
from model67 import model,legendre
def phase_model(n):return model()
def polybasis(n):return list(map(P,legendre()))
G=52; H=63; L=2*G; J=H
a=A(1)/25
phi0=1/(2*A.pi()).sqrt()
def gamma(x):return phi0*(-x*x/50).exp()/5
def lattice():
    return [phi0*(-(A(2*j+1)/(2*G)-H)**2/2).exp()/G for j in range(L*J)]
def prog(z,k,v):
    y=[v]
    for i in range(k-1):y.append(y[-1]*z)
    return y
def integration(n,q):
    pts=[A.legendre_p_root(q,k,weight=True) for k in range(q)]
    assert all(-1<u<1 and w>0 for u,w in pts)
    assert all(u>v for (u,_),(v,_) in zip(pts,pts[1:]))
    for k in range(2*q):
        assert sum(w*u**k for u,w in pts).contains(Q(1+(-1)**k,k+1))
    ks,ts=phase_model(n)
    return [P(v) for v in ks],[[P(v) for v in row] for row in ts],polybasis(n),pts,lattice()
def sample(params,b):
    cuts,T,basis,pts,weight=params
    edge=[p(b) for p in cuts]
    S=[];W=[];pan=[]
    for i,t in enumerate(T):
        h=(edge[i+1]-edge[i])/2
        X=P([(edge[i+1]+edge[i])/2,h])
        act=sum((p(b)*y for y,p in zip(basis,t,strict=True)),P([]))
        assert h>A('3.25')
        diff=act-X
        anti=diff.integral()*(2*h*a)
        group=[]
        for u,w in pts:
            v=act(u); mass=h*w*gamma(X(u))
            assert abs(v)<45 and mass>0
            group.append((len(W),diff(u),anti(u)))
            S.append(v); W.append(mass)
        pan.append((act(-1),act(1),anti(-1),anti(1),group))
    assert sum(W)<2
    z=[(s/G).exp() for s in S]
    fac=[(s*(A(1)/(2*G)-H-s/2)).exp() for s in S]
    # y=-H+(k+1/2)/G, k=p*L+l.  A common row factor phi(y) cancels.
    U=M([prog(t,L,v*w) for t,v,w in zip(z,fac,W)])
    v=[prog(t**L,J,A(1)) for t in z]
    V=M(v).transpose()
    # All atoms contribute at every site. Build three positive Vandermonde sums.
    D=V*U
    D1=M([[y*s for y in row] for row,s in zip(v,S)]).transpose()*U
    D2=M([[y*(s*s) for y in row] for row,s in zip(v,S)]).transpose()*U
    coeff=[[],[],[],[]]
    for j in range(J):
        for k in range(L):
            p=D[j,k]
            assert p>0
            g=D1[j,k]/p
            var=D2[j,k]/p-g*g
            assert abs(g)<45 and var.lower()>0
            mu=weight[j*L+k]
            for dest,c in zip(coeff,(g,g*g,var,g*var)):dest.append(mu*c)
    g,g2,dg,gd=map(P,coeff)
    value=energy=rank=A(0)
    for i,(sl,sr,pl,pr,group) in enumerate(pan):
        num=den=A(0)
        for j,dx,primitive in group:
            s,w,t,f=S[j],W[j],z[j],fac[j]
            # Stein derivative of risk, expressed through conditional variance.
            avg=f*g(t)
            cost=s*s+f*g2(t)-2*s*avg+a*dx*dx
            force=2*(s-avg+f*(gd(t)-s*dg(t))+a*dx)
            value+=w*cost
            energy+=w*force**2
            num+=w*(cost+primitive)
            den+=w
        if i:
            jump=sl-last
            assert jump>6
            rank+=gamma(edge[i])/(a*jump)*(num/den-pl-prev)**2
        prev=num/den-pr
        last=sr
    return [value,energy,rank]
