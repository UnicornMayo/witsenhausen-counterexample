"""One geometry, quadrature and price test for all three polynomial trials."""
from pathlib import Path
import sys, os
from math import comb
from flint import arb as A, arb_mat, arb_poly as P, ctx

if not __debug__: raise RuntimeError('Assertions required')
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'verification/methods'))
import Common as data
from matrix67 import g as gamma, phi, Q, span, shapes
for path in ("Common.py","Rows.py"):
    data.checked("verification/methods/"+path)

ctx.prec=224
families=data.families()
U=A('.166922310095540647682618268095951')
M=A('3e14')
a=A(1)/25
# n -> B, phase ellipse ratio, positive sites, nodal error, q (also the lattice rate)
table={9: ('3.38','1.615',65,'1e-15',29),
       11: ('.060','40',11,'1e-22',40),
       13: ('.000247','500',8,'1e-30',50)}

def geometry(n):
    B,rho=map(A,table[n][:2])
    cuts,actions=families[n]
    def bounds(p):
        # (B z)^j=(B/2)^j sum_k binom(j,k) T_{|j-2k|}(z)
        u=[A(0)]*max(len(p),1)
        for j,c in enumerate(p.coeffs()):
            w=A(c)*(B/2)**j
            for k in range(j+1):
                u[abs(j-2*k)]+=comb(j,k)*w
        D=H=A(0)
        for j,x in enumerate(u[1:],1):
            D+=abs(x)*(rho**j+rho**(-j))/2
            H+=abs(x)*(rho**j-rho**(-j))/2
        return (u[0]-D).lower(), (abs(u[0])+D).upper(), H.upper()
    lengths=[y-x for x,y in zip(cuts,cuts[1:])]
    steps=[y[0]-x[0] for x,y in zip(actions,actions[1:])]
    for p in cuts:
        _,x,y=bounds(p)
        assert x<49 and y<A('2.1')
    for p in steps:
        lo,x,y=bounds(p)
        assert lo>A('6.48') and x<A('8.8') and y<A('.15')
        if n==9:assert lo>A('6.5') and x<A('8.2')
    maxima=[]
    for i,(row,L) in enumerate(zip(actions,lengths,strict=True)):
        lo,x,y=bounds(L)
        assert lo>A('6.5') and x<A('8.6') and y<A('.15')
        coeff=list(map(bounds,row))
        dx=sum(r for _,r,s in coeff[1:])
        dy=sum(s for _,r,s in coeff[1:])
        assert dx<A('.15') and dy<A('.002')
        assert coeff[0][1]+dx<45 and coeff[0][2]+dy<A('2.1')
        assert sum(5**k*abs(P(p)(span(-B,B))) for k,p in enumerate(row) if k)<3
        omega=y/lo+max(bounds(q*L)[2] for q in cuts[i:i+2])/25
        near=[]
        for k in (i-1,i):
            if 0<=k<len(steps):
                _,r,s=bounds(steps[k])
                near.append(omega+bounds(steps[k]**2)[2]/4+r*dy+dx*(s+dy))
        maxima.append((omega,max(near)))
    u,v=(max(t) for t in zip(*maxima))
    print('whole ellipse',n,'source and incident angles',u.str(10),v.str(10),flush=True)
    assert u<A('.8') and v<A('1.3')

def envelope():
    # Common real and complex separation and projection bounds.
    assert (A('8.75')/A('6.5')).log()+(A('8.6')*(98-A('8.6'))+A('2.1')**2)/50<16
    assert (A('6.48')*(A('6.48')-A('.30'))-A('.302')**2)/2>19
    assert A('.8')+A('.15')*A('.002')+20*A('.002')<A('1.3')
    assert A('.27')*(A('8.8')/2+A('.15'))<A('1.3')
    rem=1/(A(3).exp()-1)
    assert (A('1.3').cos()-rem)/(1+rem)>A('.2')
    assert A('.8').cos()>A('.6')
    assert 13*9*gamma(A(0))*(A('2.1')**2/50).exp()<11
    assert 6*gamma(A(49))>A('1e-22') and (A(50)/25).exp()/(6*a)<36
    assert A('4.3')*gamma(A(0))*(A(121)/50).exp()<A('4.5')
    assert A('4.5')*(a*109**2+93**2*A('4.5').exp()+2*a*25*109)<4*10**6
    assert A('4.5')*(2*a*109+(186+4*93**2)*A('4.5').exp())**2<5*10**13
    assert (A('.27')**2/2).exp()*(450+A('1.27')*225*315)<100000
    # Moving the two end segments out by 20 loses only Gaussian tails.
    tail=2*((90**2+180)*Q(A(19))+90**2*phi(A(19)))
    assert tail<A('1e-73')
    assert tail*(1+500*320000+500*12*2*1080000)<A('1e-62')
    assert (1+(A('.15')/A('6.48'))**2).sqrt()<A('1.01')
    assert A('.002')+A('.15')/A('6.48')<A('.1')
    d=A('.98')
    area=A('1.01')*A('.01').exp()/d.sqrt()
    assert area<2 and area*(A('.1')+A('1.1')/d.sqrt())<2
    assert 2*560+2*280**2+2*a*95<160000
    assert 2*280**2+a*95**2+2*a*9*95<160000
    assert 2*160000/A('.6')<540000
    assert 11*(160000+345*160000**2)+A('31.25')*12*540000**2<M

def powers(start,z,n):
    v=[start]
    for _ in range(1,n):v.append(v[-1]*z)
    return v

def sample(n,b,pts,weights,G):
    # Common source rule. Store both traces for every rank difference.
    cuts,actions=families[n]
    edge=[P(p)(b) for p in cuts]
    S=[]; W=[]; panels=[]
    for i,row in enumerate(actions):
        h=(edge[i+1]-edge[i])/2
        X=P([(edge[i+1]+edge[i])/2,h])
        act=sum((P(p)(b)*z for z,p in zip(shapes[n],row,strict=True)),P([]))
        diff=act-X
        anti=diff.integral()*(2*h*a)
        group=[]
        for u,w in pts:
            s=act(u)
            mass=h*w*gamma(X(u))
            assert abs(s)<45 and mass>0
            group.append((len(S),diff(u),anti(u)))
            S.append(s)
            W.append(mass)
        panels.append((act(-1),act(1),anti(-1),anti(1),group))
    assert sum(W)<2
    # Every atom contributes at every half-step on [-65,65].
    # The likelihood at site k equals phi(y_k) * f * z^k.
    y0=A(1)/(2*G)-65
    Z=[(s/G).exp() for s in S]
    F=[(s*(y0-s/2)).exp() for s in S]
    stride=2*G
    U0=arb_mat([powers(f*w,z,stride) for z,f,w in zip(Z,F,W,strict=True)])
    high=[powers(A(1),z**stride,65) for z in Z]
    D=arb_mat(high).transpose()*U0
    N=arb_mat([[u*s for u in row] for row,s in zip(high,S,strict=True)]).transpose()*U0
    first=[]; second=[]
    for j in range(65):
        for k in range(stride):
            assert D[j,k]>0
            g=N[j,k]/D[j,k]
            assert abs(g)<45
            w=weights[j*stride+k]
            first.append(w*g)
            second.append(w*g*g)
    p,q=P(first),P(second)
    dp,dq=p.derivative(),q.derivative()
    value=energy=rank=A(0)
    for i,(sl,sr,pl,pr,group) in enumerate(panels):
        num=den=A(0)
        for j,dx,primitive in group:
            s,w,z,f=S[j],W[j],Z[j],F[j]
            mean=p(z)
            r=q(z)-2*s*mean
            cost=s*s+f*r+a*dx*dx
            force=2*s+f*((y0-s)*r+(z/G)*(dq(z)-2*s*dp(z))-2*mean)+2*a*dx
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
    return value,energy,rank

def samples(n):
    b0,_,m,_,q=table[n]
    G=q
    B=A(b0)
    pts=[A.legendre_p_root(q,k,weight=True) for k in range(q)]
    assert all(-1<u<1 and w>0 for u,w in pts)
    assert all(u>v for (u,_),(v,_) in zip(pts,pts[1:]))
    for k in range(2*q):
        assert sum(w*u**k for u,w in pts).contains(A(1+(-1)**k)/(k+1))
    weights=[phi(A(2*j+1)/(2*G)-65)/G for j in range(130*G)]
    vals=[]
    for i in range(m):
        b=B*(A.pi()*(2*i+1)/(4*m)).cos()
        j,f,r=sample(n,b,pts,weights,G)
        h=j-345*f-A('31.25')*r
        print("net sample",n,i,h.str(40),flush=True)
        vals.append((j,f,r,h))
    return vals


def coefficients(vals):
    m=len(vals)
    return [sum(z*((2*i+1)*j*A.pi()/(2*m)).cos() for i,z in enumerate(vals))*
            (1+int(j>0))/m for j in range(m)]

def value(c,t):
    u,v=A(1),t
    s=c[0]+c[1]*v
    for a in c[2:]:
        u,v=v,2*t*v-u
        s+=a*v
    return s

def price_gap(c,R,delta):
    # The interpolation error is a value bound. Differentiate only P.
    m=len(c)
    E=2*m*delta+4*M/R**m/(1-1/R)+A('1e-62')
    K=-4*c[2]-sum(k*k*(k*k-1)*abs(c[k])/3 for k in range(3,m))
    return E,K

def certify(n):
    print('Groups',n)
    b,rho,m,d,q=table[n]
    B,R,delta=A(b),A(rho)**2,A(d)
    geometry(n)
    vals=samples(n)
    assert len(vals)==m
    u,v=map(A,{9:('3.5e-7','4.1e-8'),11:('6.3e-7','1.36e-7'),13:('8e-11','2.8e-12')}[n])
    assert all(abs(f)<u**2 and abs(r)<v**2 for j,f,r,H in vals)

    h=A(10)/5**(2*q)
    C,F=4*10**6,5*10**13
    D=n*C*h
    D2=n*F*h
    w=2*10**5/((2*A.pi()*A('.27')*q).exp()-1)+A('1e-73')
    print('lattice error',w.str(12))
    Df=182*(2*D).sqrt()+D2.sqrt()+2*w
    Dr=2160*(2*D).sqrt()+2*A(12).sqrt()*(6*A('1e11')*(C+50000)*h+w)
    net=D+2*w+500*((2*u+Df)*Df+(2*v+Dr)*Dr)
    print('common nodal error',net.str(12))
    assert net+A('1e-62')<delta
    c=coefficients([v[3] for v in vals])
    left=2*(A('.05')/B)**2-1 if n==9 else A(-1)
    E,K=price_gap(c,R,delta)
    print('uniform price error and concavity margin',E.str(13),K.str(13))
    assert K>A({9:'8.6e-8',11:'6.69e-11',13:'1.92e-20'}[n])
    last=sum(c)-E
    intercept=value(c,left)-E
    if n==9:
        x,z=intercept-U,last-U
        assert x>A('5e-11') and z>A('4.56e-7')
        print('price margins at .05 and 3.38',x.str(14),z.str(14))
        line=lambda x: A('5e-11')+A('3.98e-8')*(x-A('.05')**2)
        assert line(B**2)<A('4.56e-7') and line(A('2.7'))>A('1.074e-7')>A('1.05e-7')
        print("one chord, margin above short completion", (line(A('2.7'))-A('1.05e-7')).str(12))
        return
    slope=(last-intercept)/B**2
    print('lower at zero',intercept.str(40),'slope lower',slope.str(16))
    if n==11:
        assert intercept>A('.16692231009554017384') and slope>A('7.1268e-8')
        debit=A('3.26e-16')
        bound=U-intercept+debit
        assert bound<A('.80e-15')<slope*A('.000107')**2
        print("eleven-panel budget",bound.str(14),"single chord suffices")
    else:
        assert intercept>A('.16692231009554064768247581') and slope>A('1.08459e-7')
        gap=U-intercept
        print('gap upper',gap.str(14))
        assert gap<A('1.425e-22')
        # The scalar and recovery arguments use the same eight samples.
        sys.path.insert(0,str(root/'verification/scalar'))
        import phase_debit
        module=sys.modules[__name__]
        phase_debit.check_price(module,vals)
        phase_debit.check_membership(module,A)


if __name__=='__main__':
    envelope()
    for n in table:
        certify(n)
    print('PASS three price lines and all price applications')
