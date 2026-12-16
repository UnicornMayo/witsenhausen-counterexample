"""Optional extension to two continuous parameter families. Uses the E.2 error estimate."""
from flint import arb as A, arb_series as Jet, ctx
from os import environ,fstat
from pathlib import Path
from hashlib import sha256
assert __debug__
fstat(int(environ["WITS_SHARED_SLOT_FD"]))
ctx.prec,ctx.cap=160,3
print('Transfer',sha256(Path(__file__).read_bytes()).hexdigest(),ctx.prec,flush=True)
def row(s):return tuple(map(A,s.split()))
def show(*xx):print(*[x.str(12) if isinstance(x,A) else x for x in xx],flush=True)
a,h,H,Q,P,l,d,y0=row('.04 .59 3.16 .27 .17 1.52 8.60 .28')
D=d+A('.84')
# The single and opposing constraints for high risks.
assert A('4.40')+(P-A('.092'))/(A('.02')*H)>A('5.63')
assert P+a*y0*(A('8.80')-y0)<Q and 4*y0<H
assert P+a*y0*d<Q and a*y0*A('.84')<A('.014')
assert 4/H<2*A('1.4').sqrt() and 4*l/H<3
assert (A('.078')-A('.084')/(d-l))/D>A('.006')
assert A('.0276')<A('.014')*2*A('1.4').sqrt()
assert A('.0336')-A('.064')/D<A('.027')
assert A('.027')*l<A('.042')
def target(y):return A('.684')+a*y*(A('8.8')-y)
for y,c in [(l,A('.75')),(H,A(2)/3)]:
    for t in (A(0),A(1)):
        assert -A('.056')*t+y*(-A('.008')+(A('.0336')-A('.064')/D)*t)<A('.004')
    # Weighted two-signal support with j = 3.
    v=y*y/4; u=A(3).log()/2; k=1+c*v; b=1+2*c*v
    E=b.sqrt()/k*(-v/(2*b)-v*(c*u)**2/(k*b)).exp()/(u/b).cosh()
    gain=y*y*A(3).sqrt()/2*(-v/2).exp()*E-target(y)
    show('weighted endpoint and excess over R+.004',y,gain)
    assert gain>A('.00295')
assert 2/H**2>A('.08')/target(l)+((A('8.80')-2*l)/(25*target(l)))**2
# After the short derivative bound at h. The polynomial is concave.
assert A('3.5')*h>4/H
assert A('.049')*h*A('.84')<a*A('.84')**2
assert A('1.124')*h*h/2>P
assert 1-A('1.75')*h*h<A('3.5')*h*(d-h)
for t in (A(0),A(1)):
    p=P-A('.014')*t; b=P-A('.078')*t
    k=A('1.124')-A('3.5')*p; x=d+A('.84')*t-h
    assert k*h>2*a*(A('4.40')-h)
    margin=k*h*x+p+k*h*h/2-b-a*x*x
    show('opposing low-risk endpoint, slack',t,margin)
    assert margin>A('.025')

# The three scalar support tests alone. Use the existing 1e-6 absolute error.
step=A(1)/20
nodes=[(z,step*(-z*z/2).exp()/(2*A.pi()).sqrt()) for z in (j*step for j in range(-160,161))]
def prices(y):
    u=y*y; w=u**5/100
    J=1+7*u/5+3*w; L=7*u/10-1+w
    F=0
    for z,p in nodes:
        M=J*(-z*y-u/2).exp()
        K=L+z*y
        den=M+K
        if not (den[0] if isinstance(y,Jet) else den)>0:return None
        F+=p*((K+2)*M-1)/den
    C=u*F-J*P
    f=C-a*y*(A('8.8')-2*y)
    return (f-L*Q,f-L*(P+a*y*(A('8.80')-y)),C-a*y*(d-y)+A('.10')*y/(d-y)-L*Q)
def test(x,y,U,V,i=0):
    assert i<15
    M=prices(Jet([x.union(y),A(1)]))
    if M:
        gap=min(min(u.lower(),v.lower())-(y-x)**2/4*max(A(0),w[2].upper()) for u,v,w in zip(U,V,M))-A('1e-6')
        if gap>A('.0009'):return 1,i,gap
    z=(x+y)/2
    W=prices(z)
    m,k,g=test(x,z,U,W,i+1); n,j,r=test(z,y,W,V,i+1)
    return m+n,max(j,k),g.min(r)
show('panels, depth and least high-risk margin',*test(y0,l,prices(y0),prices(l)))
print('PASS continuous parameter families and three high-risk tests')

