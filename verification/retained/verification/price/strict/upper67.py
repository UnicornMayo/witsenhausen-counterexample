"""A separate bounded-interval computation of the full modified E1 trial at phase zero."""
from model67 import A,P,ctx,full,legendre,base,home
from flint import arb_mat
from hashlib import sha256
ctx.prec=224
def phi(t):return (-t*t/2).exp()/(2*A.pi()).sqrt()
def normal(t):return (t/A(2).sqrt()).erfc()/2
def g(x):return phi(x/5)/5
def seq(t,n,p=A(1)):
    u=[p]
    for _ in range(n-1):u.append(u[-1]*t)
    return u
def price():
    X,C=full()
    cuts=[A(p[0]) for p in X]
    rows=[[A(p[0]) for p in c] for c in C]
    assert len(cuts)==20 and len(rows)==19
    for j,c in enumerate(rows):
        l,r=cuts[j:j+2]
        assert 0<r-l<12
        assert sum(map(abs,c[1:]))<A('.20')
        if j==0 or j==18:
            assert all(69 < abs(v) and sum(map(abs,c)) < abs(v)+10 for v in (l,r))
        else:
            assert r-l<11 and all(abs(v)<70 for v in (l,r)) and sum(map(abs,c))<65
            assert sum(abs(v)*4**k for k,v in enumerate(c) if k)<1
    # Beyond the listed panels the actions continue from the stated shifts
    # with (modified) positive slope 2e-11, independent of the archived zero slope.
    for j in range(2):
        assert abs(A(base['exterior'][j]['shift']))<abs(cuts[-j])+10
        assert abs(cuts[-j])>80
    order=46;G=80;H=88
    rule=[A.legendre_p_root(order,k,weight=True) for k in range(order)]
    assert all(-1<t<1 and w>0 for t,w in rule)
    assert all(s[0]>t[0] for s,t in zip(rule,rule[1:]))
    shapes=list(map(P,legendre()))
    masses=[];centers=[];signal=[];weights=[];movement=A(0)
    for j in range(1,18):
        c=rows[j]
        centers.append(c[0])
        l,r=cuts[j:j+2]
        f=sum((v*z for v,z in zip(c,shapes,strict=True)),P([]))
        mass=A(0)
        for z,w in rule:
            x=(l+r+(r-l)*z)/2
            s=f(z)
            q=(r-l)*w*g(x)/2
            signal.append(s);weights.append(q)
            assert abs(s)<65 and q>0
            mass+=q
            movement+=q*(s-x)**2/25
        masses.append(mass)
    assert sum(masses)<2
    margins=[]
    for j in range(16):
        d=centers[j+1]-centers[j]
        assert 6<d<A('10.3')
        L=abs((masses[j]/masses[j+1]).log())
        margins.append(d*(d-A('.4'))/2-L)
    print('movement',movement,'remote log margin',min(m.lower() for m in margins).str(15))
    assert len(margins) == 16 and all(m>14 for m in margins)
    for j,m in enumerate(margins): print('ALL-margins',j,m.str(25))
    eps=1/((A(14)).exp()-1)
    b=A('.22')
    assert ((b*A('5.35')).cos()-eps)/(1+eps)>A('.30')
    assert (65**2*(1+1/A('.30')))*(b*b/2).exp()*2<50000
    # Half-shifted, full real line rule through 88, no masks.
    L=2*G
    data=[(s,(s/G).exp(),q*(s*(1/A(L)-H-s/2)).exp()) for s,q in zip(signal,weights)]
    T=arb_mat([seq(t,L,w) for s,t,w in data])
    val=movement
    for s,w in zip(signal,weights):val+=w*s*s
    # Integrate the squared unnormalized first moment divided by the density.
    A0=arb_mat([seq(t**L,H) for s,t,w in data]).transpose()*T
    A1=arb_mat([seq(t**L,H,s) for s,t,w in data]).transpose()*T
    for j in range(H):
        for k in range(L):
            y=A(2*(j*L+k)+1)/L-H
            assert A0[j,k]>0
            val-=phi(y)*A1[j,k]**2/A0[j,k]/G
    # Global error. The (subtracted) integrand alone has the same bound.
    t=A('22.9')
    observation=50000*(2/((2*A.pi()*G*b).exp()-1)+2*phi(t)/t)
    assert g(A(0))*(A(11)**2/50).exp()<1
    assert A('5.5')*(A('1.65')*131**2+A('0.04')*150**2)<200000
    assert A('5.5')*A('1.875')<11 and A('70')+A('5.5')*A('2.125')<84
    source=17*200000*11/A(4)**(2*order)
    t=A(69)/5
    # On X>69, .04(2X+10)^2 + (X+75)^2 <= 6 X^2.
    assert A('.04')*(2+10/A(69))**2+(1+75/A(69))**2<6
    exterior=12*25*(normal(t)+t*phi(t))
    print('mesh value',val)
    print('observation source exterior',observation.str(13),source.str(13),exterior.str(13))
    err=source+observation+exterior
    print('enclosure',(val+A(0,err)).str(50))
    assert err<A('1e-37')
    assert val-err>A('.166922310095540647682618268095948')
    assert val+err<A('.166922310095540647682618268095951')
    print('PASS full modified trial')
if __name__=='__main__':price()
