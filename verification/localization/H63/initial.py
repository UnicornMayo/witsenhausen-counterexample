"""Independent directed checks. Use python-flint 0.9.0 and enabled assertions."""
from flint import arb as A, ctx
from math import comb
if not __debug__: raise RuntimeError
ctx.prec=176
def vals(x): return tuple(A(a) for a in x.split())
def Q(x): return (x/A(2).sqrt()).erfc()/2
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
a,h=A('.04'),A('.59')
# Unrelated to supplied Chebyshev polynomial. Use geometric expansion in (1-exp(-|u|))/2.
def binary(d,j=1,N=40):
    L=A(j).log()
    T=A(0)
    for k in range(N):
        b=A(2*k+1)/2
        c=A((-1)**k *sum(comb(N,t) for t in range(k+1,N+1)))/(2**N)
        T+=c*sum((b*b*d*d/2+u*b).exp()*Q(b*d+u/d) for u in (L,-L))
    return d*d*(L/2-d*d/8).exp()*T
for z,c in ((2,'1.031'),(3,'1.24')):
    u=A(z).sqrt()
    assert 4*u*Q(u)/phi(u)-2>A(c)
assert A('1.031')>3*A(46)/135 and A('1.5')*A(3).sqrt()<A.pi()
for d in vals('1.5 3.6'): assert binary(d)>A('.696')
assert binary(A(2))>A('.82')
# lower every affine by midpoint tangent to the exponential of each log chord
xs=[A(97)/30]+[A(i)/100 for i in range(324,601,2)]
ls=[binary(x).log() for x in xs]
assert binary(xs[0])>A('.82') and (A(47)-8*A('3.16'))/30<A('.82')
for x,y,l,r in zip(xs,xs[1:],ls,ls[1:]):
    for z,k in ((x,l),(y,r)):
        m=(l+r)/2
        v=m.exp()*(1+k-m)
        assert v>A('1.984')-A('.36')*z
        assert v>(47-8*z)/30
for P,c in (vals('.17 2.2'),vals('.13 2.38')):
    assert A(47)/30-2*P-(A(8)/30+2*a*c)**2/(4*a)>0
assert A('3.90')-A('.36')*A('7.70')>A('1.12')>A('.51')+a*A('3.85')**2
assert (940-8*92)*100==68*300 # exact equality, strict binary lower
print("Binary barriers and risk separation passed.")
# Passing draw. Check lattice implications exhaustively.
for i in range(-480,151):
    g0,g1=(128,137) if i<=0 else (123,143) if i<=120 else (117,150)
    for j in range(max(0,i+g0), i+g1+1):
        n=16 if i<=95 else 17 if i<=120 else 19
        if j<=218: assert n<=16
        if j<=237: assert n<=17
for r in (0,95,120,150):
    for i in range(-480 if r==0 else 0,r+1):
        g0,g1=(128,137) if i<=0 else (123,143) if i<=120 else (117,150)
        if not r:
            assert g0>=128 and A(g1+1)/20+A(2)/19*(A(g1+1)/160+A('.0125'))<7
        else:
            lo=A(g0-1)/20-A(2)/19*((i+1)//2)/80
            hi=A(g1+1)/20+A(2)/19*112/80
            assert lo>A('5.70' if r==150 else '6.02')
            assert hi<A('7.70' if r==150 else '7.35')
assert A('1.52')*A('.01')>A('.112')**2
print("Spacing windows passed.")
for row in ('.17 .352 .08 .27 724','.154 .372 .08 .27 17699',
            '.17 .3324 .04135 .27 23','.156 .35875 .04 .27 6444',
            '.17 .188 0 .2077 23','.17 .216 0 .219 1216'):
    P,K,l,q,b=vals(row)
    v=A('.275')
    F=q-P-A('.115')*v*v
    G=A('.625')-A('.7')*q-A('1.4')*P+l+A('.23')*v
    assert G>0 and (4*F*G-K*K)*10**6>b
for row in ('.17 4.4 0 0','.154 4.65 0 0','.17 8.6 .17 .09','.156 9.44 .092 .099'):
    P,d,Y,g=vals(row)
    b=2*a*d if g==0 else a*d+(Y-P)/d
    assert b/a>2*A('3.16')
    if g==0: upper=2*a*(d-h)
    else:
        assert (A('.528')+A('3.5')*(A('.17')-P))*h**2/2>g
        upper=a*(d-h)+(Y-P-g)/d
        K,l=vals('.3324 .04135' if d<9 else '.35875 .04')
        assert K>a*d+(Y-A('.27'))/d and a+(A('.27')-Y)/d**2>l
    assert upper<A('.31')+2*(A('.17')-P)
    for y,j,L in (vals('1.52 2.25 1.0052'),vals('3.16 3.61 1.4975')):
        assert binary(y,j)>L>j*P+P+y*(b-a*y)
assert a*A('2.08')**2>A('.17')
for P,L in (vals('.11 .098'), vals('.13 .108'), vals('.17 .132')):
    assert A('.08')/(A('.608')+A('3.5')*(A('.17')-P))<L
assert (1-h*h/2)**2*A('1.5')>1
assert 1-A('1.5')*h*h>A('.76')-A('.002')*(20-A('4.75')/h)**2
assert A('.038')*A('4.75')**2>A('.17')+a*(A('8.6')-A('4.75'))**2
for row in ('5.70 7.70 2.38 4.19','6.02 7.35 2.54 4.04','5.10 8.06 2.08 4.36','5.45 8.60 2.28 4.61'):
    dl,du,hl,hu=vals(row)
    assert A('.038')*(dl-hl)**2>A('.17')+a*hl**2
    assert A('.038')*hu**2>A('.17')+a*(du-hu)**2
d=A('5.70')
assert (A('.038')*A('.56')**2-a*A('.44')**2)*d*d>A('.11')
assert d*(1-A('.098')*A('.44')-A('.132')*A('.56'))>A('5.03')
L=A('.039573')
assert (1-L)*d-(A('.132')-L)*A('4.19')>A('5.08')
print("Intermediate contacts, displacements, movement, radii and initial gaps passed.")
def q(x): return Q(x/5)
def gaussian_moments(m,u,v):
    p=q(m+u)-q(m+v)
    t=5*(phi((m+u)/5)-phi((m+v)/5))
    return (p,t-m*p,(25+m*m)*p+5*((u-m)*phi((m+u)/5)-(v-m)*phi((m+v)/5)))
# Reflection about s. E_earlier[g] below m+.04 at observation m+3.5.
for row in ('7.50 2.38 .047 4.15 8.06 4.53 5.10 1.88 .2077 .36',
            '12.60 2.08 .040 4.40 8.60 4.78 5.45 2.74 .219 .449'):
    m,c,L,R,d,l,P,B,E,W=vals(row)
    M=q(m-c)-q(m+A('2.75'))
    delta=-L*gaussian_moments(m,-c,0)[1]/M
    V=L*L*gaussian_moments(m,-c,R)[2]/M
    x=A('3.5')
    p,t,_=gaussian_moments(m-25*x*L,A(0),R)
    scale=(25*(x*L)**2/2-m*x*L).exp()
    eps=A('1.025')*L*t*scale/(p*scale+q(m-c)-q(m))
    Bl=(M/q(m+A('2.75'))).log()-(V-a*a).max(0)/2
    assert delta<a and eps<a and Bl>B
    assert (L*c+eps)*(-x*L*c-(L*c)**2/2).exp()>eps
    print("earlier",*[i.str(10) for i in (delta,V,eps,Bl)])
    b=A('.2')
    beta=1-b-(1-b).log()
    for t,E0 in ((l,W),(P,E)):
        D,U=t+a,t-a
        Y=D/2-(B+A(4).log())/D
        H=D/2-(B-beta)/D
        Hp=A(1)/2+(B-beta)/D**2
        objective=U**2*(Q(H)-Q(l))
        derivative=2*objective/U-U**2*phi(H)*Hp
        assert t-Y<x and U*b*Y>1 and Y>A('1.50')
        assert U*H*Hp>5 and H<l and B>beta
        assert objective>E0 and derivative>A('-.44')
        print("clipped levels",*[i.str(10) for i in (t,Y,objective,derivative)])
    assert W+A('.51')-A('.17')-a*l*(d-l)>A('.058')
    assert 2*l>d and d-P<A('3.16')
for y in vals("3.16 3.82"):
    assert binary(y,3)>A('1.02')*(A('.46')*(A('3.82')-y)).exp()
print("Far-tie tests passed.")
for row in ('7.50 15.20 4.15 5.63','15.20 23.30 4.40 8.53'):
    yl,yh,R,U=vals(row)
    lower=(q(yl-A('2.08'))/q(yl+A('2.75'))-1).log()
    upper=(q(yh-A('4.36'))/q(yh+R)-1).log()
    assert lower>A('1.25')+A('.386')**2*((A('3.416')+A('.19')*A('1.25'))**2+1)/8
    assert upper<U
    z=yl-25*A('.047')*(A('3.416')+A('.19')*U)
    shift=A('.047')*gaussian_moments(z,A(0),R)[1]/(q(z-A('2.08'))-q(z+R))
    assert shift<A('.055')
    print("match",*[i.str(10) for i in (lower,upper,shift)])
assert A('.0014')*(1-A('-.90').exp())<A('.00085')
assert A('.001')*(1-A('-.90').exp())<A('.00059561')
print("Initial match and occupation implications passed.")
# Independent separated curvature test. Piecewise linear Y_B on 1/400 mesh.
# Integrate cubic times chord by Gaussian moments. No logistic series.
from functools import cache
B=A('1.72')
def Y(K,z): return K/(1+(K*(B-z)).exp())
N=400
@cache
def grid(i):
    x=A(i)/N
    p=phi(x)
    moments=[Q(x),p]
    for j in range(2,5):
        moments.append(x**(j-1)*p+(j-1)*moments[j-2])
    return x,moments
def cut(K,W,d,D):
    stop=1080 if D else 700
    J=-D*phi(A(0))*Y(K,A(0))
    for i in range(stop):
        x,v=grid(i)
        y,w=grid(i+1)
        h=K+2*(W if D and i<N else -d)
        b=Y(K,x)
        m=N*(Y(K,y)-b)
        for j,f in enumerate((-D*h,D-2,h,-1)):
            J+=f*((b-x*m)*(v[j]-w[j])+m*(v[j+1]-w[j+1]))
    return J-10*K**3/(48*A(3).sqrt()*N**2)
def fee(K,W,D):
    Z=K*(-K*B).exp()
    return W*Z*(-2*K/W).exp()+D*phi(A(0))*Z*(Z/2+2*W)/K
def cubic(K,d,z,D):
    return (K-2*d)*(z*z-D)-z*(z*z+2-D)
K=A('3.90')
X=A('1.82')
# Lower step function for tail expectation under Z>=X.
p=Q(X)
M=sum(Y(K,grid(i)[0])*(grid(i)[1][0]-grid(i+1)[1][0]) for i in range(728,2000))/p
assert M>A('3.16') and p*(M-A('.035'))**2/(1+2*p)>A('.27')
assert Y(K,X)>2/X+A('1.20') and Y(K,X)>2*X/(X*X-1)+A('.55')
u=A('1.20')+(A('.27')/Q(A(1))).sqrt()
assert 2*phi(A(0))*u*(-K).exp()/(K-u)<A('.035') and u<K
R=1-Q(A(1))
assert (A('.27')/R).sqrt()+phi(A(0))*(K*(1-B)).exp()/R<A('.60')
for x in vals('1.20 1.50'):
    D=0 if x<A('1.3') else 1
    V=2*x/(x*x-D)
    W=A('.55') if D else A('1.20')
    assert V*V*Q(x)>A('.27') and W<V and V+W<K
for K,C in (vals('3.90 .15'),vals('4.10 .007'),vals('5.27 .001')):
    W=A('1.20')
    z=A('1.75')
    d0=A('.20') if K<4 else A('.60')
    assert cut(K,W,d0,0)>0 and cubic(K,d0,z,0)>0
    u=[]
    ds=vals('0 .2 .6')
    for d in ds:
        r=K-2*d
        if r*r<8:
            f=cut(K,W,d,0)+K*(r*Q(z)+(r*z-z*z-4)*phi(z))
        else:
            assert cubic(K,d,z,0)>0
            t=(r+(r*r-8).sqrt())/2
            f=K*(r*Q(t)-2*phi(t))
        u.append(f-fee(K,W,0))
    left=A(0)
    for i in range(2):
        slope=(u[i+1]-u[i])/(ds[i+1]-ds[i])
        left=left.min(u[i]-slope*ds[i]-slope*slope/A('3.16'))
    assert left+u[0].min(0)>-C
    print("broad loss",K.str(4),(-left-u[0].min(0)).str(10))
for row in ('4.52 .45 3.983 2.801 .028','4.52 .35 3.983 3.099 .0123',
            '4.72 .40 4.217 3.236 .0085','4.72 .37 4.217 3.316 .0066','5.27 .55 4.838 3.559 .0033'):
    K,W,t0,t1,C=vals(row)
    assert cut(K,W,W,1)>0 and cubic(K,W,A('2.70'),1)>0
    total=2*fee(K,W,1)
    for z,d in [(t0,A(0)),(t1,W)]:
        assert cubic(K,d,z,1)>0 and z>A('2.70')
        total+=K*(z*z-3)*phi(z)/(z*z-1)
    assert total<C
    print("narrow loss",K.str(4),W.str(4),total.str(10))
# Iterated conditional variance bound using verified widths and gap-specific costs.
for row in ('.85 3.90 8.40 .053','1.20 4.10 9.30 .053','1.20 4.10 8.40 .04619',
            '1.20 4.52 8.68 .039573','1.20 4.72 9.30 .039609'):
    w,G,H,cap=vals(row)
    C=A('.15') if G<4 else A('.007')
    lower=A('1.81')-w*w+w**4/8-C
    assert lower>A('.08')
    for i in range(14):
        w=H*A('.08')/lower
        assert w<A('1.20')
        lower=lower.max(A('1.81')-w*w+w**4/8-C)
        v=(w*w/4).min(w*w*(7*w*w/8).exp()/12)
        cost=C+A('.27')
        for r in ('4.52 .45 .028','4.52 .35 .0123','4.72 .40 .0085','4.72 .37 .0066'):
            K,W,Z=vals(r)
            if G>A('4.5') and (G>A('4.7') or K<A('4.6')) and w<W: cost=cost.min(Z)
        lower=lower.max(A('2.08')-(4+2*w*w)*v+8*v*v-cost)
    assert A('.08')/lower<cap
    print("upper slope",G.str(4),(A('.08')/lower).str(10))
# Lower slope by direct Gaussian tail moments, using the envelope on each side.
for L,h0 in (vals('.04619 4.19'),vals('.039675 4.40'),vals('.04240 4.61')):
    assert h0*L<A('.20') and A('.17')+a*L*h0**2/(1+L)<A('.205')
d=A('7.88').sqrt()
for M,C0,t0,cap in (vals('24 2.60 3.04 .0210'), vals('32 4 3 .0205')):
    E=2+(d*d-1)*A('.205')+8*phi(d)**2/(d*d-1)
    for r,C,qm in ((A('3.125'),A('.20'),5/(2*phi(A('.20')))),(t0,C0,5/phi(M/5))):
        assert (2*d+C-A('3.50'))*(d+C)*(1+((d+C)**2-(d+A('.2'))**2)/2).exp()>qm
        assert r>d and (r*r-d*d)*(2*r+C)<4*r
        moments=[Q(r),phi(r)]
        for j in range(2,5): moments.append(r**(j-1)*phi(r)+(j-1)*moments[j-2])
        E+=sum(u*(moments[i+2]-r*r*moments[i]) for i,u in enumerate([C*C,4*C,4]))
    assert 2*a/(2*a+E)>cap
    print("lower slope",M, (2*a/(2*a+E)).str(10))
