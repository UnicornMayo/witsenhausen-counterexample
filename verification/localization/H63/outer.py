"""Independent H63 numerical cross-checks. Python 3.12, python-flint 0.9.0.
No certificate imports. Runs in a scratch directory with python3 -B outer.py
"""
from flint import arb as A, acb as C, ctx
from fractions import Fraction
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=144
def vals(s):return tuple(map(A,s.split()))
def num(x):return x.str(13)
def integ(f,a,b):
    y=C.integral(lambda x,_: f(x),a,b)
    assert y.is_finite() and y.imag.contains(0)
    return y.real
norm=(2*A.pi()).sqrt()
def phi(z):return (-z*z/2).exp()/norm
def gam(z):return phi(z/5)/5
def Q(x):return (A(x)/A(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def logit(v):return (v/(1-v)).log()
a=A('.04')
def binary(d,R):
    # Harmonic product of R*phi(x), phi(x-d). Discard positive tails on both sides.
    return integ(lambda x:d*d/norm/((x*x/2).exp()/R+((x-d)**2/2).exp()),-16,d+16)
print('H62, independent direct integration of suffix and binary cost')
for line in ['7.5 10.4 4.19 .10 4 7.20 .00424',
             '10.4 15.20 4.36 .135 4.15 7.50 .01420',
             '15.20 23.30 4.36 .135 4.40 8.05 .01420']:
    m0,m,C0,L,H,d,goal=vals(line)
    z=(1+A('.95').sqrt())*H
    b=H-A('.25')
    assert d<z and a*d>A('.002')*H
    def old(x):
        net=integ(lambda h:gam(x+h)*(A('.038')*h*h-a*(d-h)**2),b,H)
        net+=integ(lambda h:gam(x+h)*a*((z-h)**2-(d-h)**2),H,z)
        net-=integ(lambda h:gam(x+h)*a*(d-h)**2,z,65)
        # h>=65: (h-d)^2 <= (x+h)^2
        net-=a*25*((x+65)*gam(x+65)+q(x+65))
        return net/q(x+b)
    prior=old(m0).min(old(m))
    J,w,p,r=vals('5.70 .59 .08 4.60')
    N=q(m+b)
    alpha=(q(m-C0)-q(m)+integ(lambda h:(J*L*h).exp()*gam(m+h),0,b))/N
    y=d/2+(alpha.log()+logit(p))/d
    assert 0<y<J and p*d*d*y>2*d+w and L*b<w
    f=binary(d,alpha)+d*d*(Q(16)+Q(d+16))
    f+=(2*w*d+w*w+p*d*d)*Q(d-y)+d*d*(q(m)/N-1)*Q(J-L*b)
    assert d+4-r>2/(d+4) and N*(4*r+8).exp()>1
    f+=(d+4)**2*Q(d+4-r)/N+(4*r+16)*phi(r)+20*Q(r)
    assert prior-f>goal
    print('H',num(H),'old less movement',num(prior),'new risk upper',num(f),'gain',num(prior-f))

print('Entry §5, direct quadrature of the source and tilted first moments')
def prefix(m,c,r,R,L):
    M=q(m-c)-q(m+r)
    delt=-L*integ(lambda h:h*gam(m+h),-c,0)/M
    V=L**2*integ(lambda h:h*h*gam(m+h),-c,R)/M
    def bias(x):
        base=lambda h:(x*L*h).exp()*gam(m+h)
        eps=A('1.025')*L*integ(lambda h:h*base(h),0,R)/(integ(base,0,R)+q(m-c)-q(m))
        assert 0<eps<A('.22') and x*eps<1 and (L*c+eps)*(-x*L*c-(L*c)**2/2).exp()>eps
        return eps
    return M,delt,V,bias
tau=A('.20')
neg=tau**2*(1+tau**2+3*tau**4+15*tau**6/(1-16*tau**2)+Q(4))
neg+=2*tau*(14*Q(4)+2*phi(A(4)))
z=A(5)
# Integrate the quadratic and cubic tails by normal recursion
neg+=(196*tau-56)*phi(z)+(56*tau-4)*(Q(5)+z*phi(z))+4*tau*(z*z+2)*phi(z)-196*Q(5)
assert neg<A('.043') and gam(A('31.86'))>A('1e-11')
print('signed remainder',num(neg))
for line in """A 7.5 2.38 .11 .10 3.16 4.30 4 .0322
A' 7.5 2.38 .11 .053 4.30 4.53 4 .0226
B 10.4 2.38 .13 .11 3.16 4.59 4.15 .0589
B' 10.4 2.38 .13 .053 4.59 4.75 4.15 .1002
C 11.65 2.08 .17 .135 3.16 4.67 4.15 .0027
C' 11.65 2.08 .17 .053 4.67 4.78 4.15 .1146
D 15.2 2.08 .17 .135 3.16 4.96 4.4 .0207
1 7.5 2.38 .11 .047 4.53 6.4 2.75 .0105 5.44
2 10.4 2.08 .17 .04 4.75 6.4 2.75 .0025 5.60
3 18.05 2.28 .17 .135 4.96 6.4 2.85 .0731 5.95""".splitlines():
    name,rest=line.split(' ',1)
    m,c,p,L,l,T,R,goal,*at=vals(rest)
    tstar=at[0] if at else T
    r0=A('2.2')
    tau=A(0) if at else A('.2')
    v=A('.4') if l<4 else A('.2')
    M,delt,V,bias=prefix(m,c,r0,R,L)
    B=(q(m-c)/q(m+R)-1).log()-(V-delt*delt).max(0)/2
    lam=gam(m+R)/q(m+R)/(1-q(m+r0)/q(m-c))
    assert B>lam*(R-r0) and (T+delt)/2<l
    b0=logit(v)
    x=lambda t:(t-delt)/2+(B-b0)/(t+delt)
    eps=bias(x(l).max(x(T)))
    u0=l-eps
    Y=1/(u0*v)
    assert A('.8')<Y<l and u0*l>2 and u0*v>2*tau
    def threshold(t,r,beta):
        d=t+delt
        return (d/2+(beta-B+lam*(R-r))/d).max(Y+(beta-b0)/d)
    def cost(t,r):
        return p+a*t*(2*r-t)+2*a*tau*(t-r)+u0*u0*(Q(l)+tau*phi(l))+(0 if at else A('.043'))
    if at:assert p+a*T*(2*R-T)<0
    # Integrals of logit and alpha*logit by subtracting their x->1-x transforms
    def prim(k,x):
        h=k+1
        return A(0) if x==0 else x**h*(x.log()-A(1)/h)/h
    def mean(i,j):
        def P(x):
            b=tau/u0
            return prim(1,x)-b*prim(0,x)+(1-b)*prim(0,1-x)-prim(1,1-x)
        return (P(j)-P(i))/((j-i)*((i+j)/2-tau/u0))
    levels=[A(0)]+[A(i)/10 for i in range(4 if l<4 else 2,11)]
    surplus=A(0)
    corners=[(i,j) for i in (l,T) for j in (r0,R)]
    gap=[-cost(i,j) for i,j in corners]
    for i,j in zip(levels,levels[1:]):
        beta=mean(i,j) if i>0 else b0
        w=j**2-i**2
        d=2*tau*(j-i)
        z=threshold(tstar,R,beta)
        assert z>A('.8') and tau*w<A('.4')*(w-d/u0)
        surplus+=((eps+delt)*w*(1+tau*z)+d)*phi(z)*(beta-b0)
        for zidx,(t,r) in enumerate(corners):
            u=t-eps;k=w-d/u
            gap[zidx]+=u*u*(k*Q(z)+tau*w*phi(z)-(k+tau*w*z)*phi(z)*(threshold(t,r,beta)-z))
    margin=cost(eps,r0).min(cost(eps,R))-surplus
    assert margin>A('.053') and all(g>goal for g in gap)
    print(name,'minimum corner',num(min(gap)),'concavity margin',num(margin))
print('Localization § far, prefix and projection')
for line in ['7.50 2.38 .047 4.15 8.06 4.53 5.10 1.88 .2077 .36 .188 2.08 4.36',
             '12.60 2.08 .040 4.40 8.60 4.78 5.45 2.74 .219 .449 .216 2.28 4.61']:
    m,c,L,R,dmax,ell,last,B,goal,low,K,cmin,cmax=vals(line)
    M,delt,V,bias=prefix(m,c,A('2.75'),R,L)
    assert 0<delt<a and 0<bias(A('3.5'))<a and (M/q(m+A('2.75'))).log()-(V-a*a).max(0)/2>B
    for idx,t in enumerate((ell,last)):
        U=t-a;D=t+a
        Y=D/2-(B+A(4).log())/D
        beta=A('.8')-A('.8').log()
        H=D/2-(B-beta)/D
        Hp=A('.5')+(B-beta)/D**2
        assert t-Y<A('3.5') and Y>A('1.5') and Y*U/5>1 and H<ell and U*H*Hp>5
        P=U**2*(Q(H)-Q(ell))
        dP=2*U*(Q(H)-Q(ell))-U**2*phi(H)*Hp
        if not idx:assert P>low and dP>A('-.44')
        else:assert P>goal
        print('t',num(t),'P',num(P),'derivative',num(dP))
    F=goal-A('.17')-A('.115')*A('.275')**2
    G=A('.625')-A('.7')*goal-A('1.4')*A('.17')+A('.23')*A('.275')
    assert 4*F*G>K*K
    gap=low+A('1.02')-A('.68')-a*ell*(dmax-ell)
    assert gap>A('.058') and Fraction(line.split()[4])-Fraction(line.split()[5])<=Fraction('3.82')
    assert A('.038')*(last-cmin)**2>A('.17')+a*cmin**2
    assert A('.038')*cmax**2>A('.17')+a*(dmax-cmax)**2
for y in vals('3.16 3.82'):
    target=A('1.02')*(A('.46')*(A('3.82')-y)).exp()
    price=binary(y,A(3))
    print('y',num(y),'B3',num(price),'required',num(target))
    assert price>target

print('H60, direct quadrature of both C terms')
R=A('.00117')
n=q(A('20.98'))-q(A('27.66'))
assert q(A('27.66'))/n<R and q(A('23.26'))/n<A('.122')
assert 25/A('23.26')<A('1.075') and 25/A('18.65')<A('1.341')
def loss(delta,w,x,V):
    L=A('2.5')+A('.35')*delta
    k=A('.607')
    B=R*(w+k)*(w*w/2).exp()
    D=R*(1+w+k)*(((1+x)**2+V)/2).exp()
    T=(4+4*delta/(L**2-delta)+(1-delta)*w*w)*Q(L)+(4*w+w*w*L)*phi(L)
    M=w*B+delta*(B**2+2*w*B)/2+R/norm*((x**2+V)/2).exp()*(
      integ(lambda z: ((4*z+2*w*(z*z-delta))*(w+z)+2+w*z)*(x*z).exp(),delta,L)
      +delta*integ(lambda z:(4*z+(2*w+D)*(1-z*z))*(w+z+k)*(x*z).exp(),0,1))
    return T,M
for idx,line in enumerate(['.59 .59','.25 .59','.25 .59','.25 .24']):
    inward=idx<2
    u,v=vals(line)
    H=A('4.61' if inward else '4.40')
    w=u+v;x=u+A('.018') if inward else w
    V=u*u/4+A('.122')*(A('.146')*u+2*A('.146')**2)
    J=A('4.31')*V*(V/2+(w*u/2+w*w*V/4 if inward else w*x)).exp()
    T,M=loss(0,w,x,V)
    k=A('1.809')-J-T-M
    slack=k-2*a*H/(u if inward else v)
    assert slack>0
    print('displacements',line,'slack',num(slack))
assert 2*a/k<A('.054')
K=A('2.07484')
for idx,line in enumerate(['.0406 .366 .366 .003','.054 .49 .49 .0053','.0406 .366 .193 .003']):
    p,w,x,V=vals(line)
    assert A('9.01')*p<w and (A('1.341')*p)**2<V
    I=(4+2*w*w)*V*(V/2+w*x).exp()
    T,M=loss(1,w,x,V)
    D=I+T+M
    print('slope test',line,'loss',num(D),'upper',num(2*a/(K-D)))
    assert K-D>2*a/p
    if idx==0:assert D<A('.099') and I+T<A('.038') and M<A('.064')
    if idx==2:assert D<A('.079')
assert 2*a/(K-A('.099'))<A('.0405') and 2*a/(K-A('.079'))<A('.0401')
assert A('.0405')*(A('4.61')+A('.122')*A('1.075'))<A('.193')
for d in vals('0 2.33'):
    bound=2*a*(A('6.68')+d)/(K-A('.038')-A('.064')*(-A('.746')*d).exp())
    assert bound<A('.356')
    print('width endpoint',num(bound))
print('Early, geometry and scalar endpoint constraints')
for line in ['7.50 15.20 4.15 5.63','15.20 23.30 4.40 8.53']:
    y0,y1,R,ell=vals(line)
    odds=lambda y,c,r:(q(y-c)/q(y+r)-1).log()
    lo=odds(y0,A('2.08'),A('2.75')); hi=odds(y1,A('4.36'),R)
    E=lambda t:A('.386')**2*((A('3.416')+A('.19')*t)**2+1)/8
    assert lo>A('1.25')+E(A('1.25')) and hi<ell
    x0=y0-25*A('.047')*(A('3.416')+A('.19')*ell)
    off=A('.047')*integ(lambda h:h*gam(x0+h),0,R)/(q(x0-A('2.08'))-q(x0+R))
    assert off<A('.055')
    print('odds limits',num(lo),num(hi),'match offset upper',num(off))
assert A('.0014')*(1-A('-.9').exp())<A('.00085')
for line in ['-.96 7.54 -.554 2.202','5.20 15 .765 4.384','10.25 19.35 1.747 5.765','15.35 27.66 2.70 8.518']:
    t0,t1,b0,b1=vals(line)
    h0,h1=vals('4.75 8.77')
    k0,k1=vals('5.12 9.02') if t0>15 else (h0,h1)
    ratio=lambda t,h,k:((q(t-h)-q(t))/(q(t)-q(t+k))).log()
    lo=ratio(t0,h0,k1);hi=ratio(t1,h1,k0)
    assert lo>b0 and hi<b1
    print('mass odds range',num(lo),num(hi))
assert q(A('20.90'))/(q(A('15.78'))-q(A('20.90')))<A('.020')
assert q(A('19.35'))-q(A('24.10'))>A('.00005')
assert q(A('27.66'))-q(A('32.78'))>A('8e-9')
print('I62 pp.14–16 direct signed logistic integrals')
B=A('1.72')
def Y(z):return K/(1+(K*(B-z)).exp())
K=A('3.90')
p=A('1.82')
assert integ(lambda z:Y(z)*phi(z),p,12)/Q(p)>A('3.18')
A0=A('1.2')+(A('.27')/Q(1)).sqrt()
assert 2/norm*A0*(-K).exp()/(K-A0)<A('.035')
assert Q(p)*A('2.945')**2/(1+2*Q(p))>A('.27')
assert (A('.27')/(1-Q(1))).sqrt()+(-K*A('.72')).exp()/norm/(1-Q(1))<A('.6')
for idx,line in enumerate(['3.90 1.2 .15','4.10 1.2 .007','5.27 1.2 .001',
  '4.52 .45 .028 3.983 2.801','4.52 .35 .0123 3.983 3.099','4.72 .40 .0085 4.217 3.236',
  '4.72 .37 .0066 4.217 3.316','5.27 .55 .0033 4.838 3.559']):
    K,W,goal,*roots=vals(line)
    delta=int(bool(roots))
    x=A('1.5') if delta else A('1.2')
    J=2*x/(x*x-delta)
    assert W<J and J+W<K and J*J*Q(x)>A('.27') and Y(p)>2*p/(p*p-delta)+W
    y=K*(-K*B).exp()
    penalty=W*y*(-2*K/W).exp()+delta/norm*y*(y/2+2*W)/K
    ds=(A(0),W) if delta else vals('0 .20 .60')
    lower=[]
    for j,d in enumerate(ds):
        def P(z,sgn):return (K+2*sgn)*(z*z-delta)-z**3-(2-delta)*z
        def left(c):
            v=-delta*Y(A(0))/norm+integ(lambda z:P(z,-d)*Y(z)*phi(z),delta,c)
            if delta:v+=integ(lambda z:P(z,W)*Y(z)*phi(z),0,1)
            return v
        c=A('2.7') if delta else A('1.75')
        if idx==0 and j==2:
            assert (K-2*d)**2<8
            bound=left(7)+K*((K-2*d)*(Q(7)+7*phi(A(7)))-53*phi(A(7)))
            assert bound>A('-.402')
        else:
            assert P(c,-d)>0 and left(c)>A('.00487')
            if delta:
                r=roots[j]
                assert r>c and P(r,-d)>0
                bound=-K*(r*r-3)*phi(r)/(r*r-1)
            else:
                b=K-2*d
                r=(b+(b*b-8).sqrt())/2
                assert r>c
                bound=K*(b*Q(r)-2*phi(r))
        lower.append(bound-penalty)
    if delta:
        floor=lower[0]+lower[1]
    else:
        pieces=[]
        for i in (0,1):
            slope=(lower[i+1]-lower[i])/(ds[i+1]-ds[i])
            pieces.append(lower[i]-slope*ds[i]-slope*slope/A('3.16'))
        floor=lower[0]+min(pieces)
    assert floor>-goal
    print('K W',num(K),num(W),'loss upper',num(-floor))
print('Entry 1024–1056 slope endpoints')
for idx,line in enumerate(['.85 8.40 .053','1.20 9.30 .053','1.20 8.40 .04619','1.2 8.68 .039573','1.2 9.30 .039609']):
    W,H,L=vals(line)
    c=A('.15') if idx==0 else A('.007')
    goal=2*a*H
    for x in [W,A('.5')]:assert x*(A('1.81')-c-x*x+x**4/8)>goal
    tests=[(H*L,A('.27')+c)]
    if idx==3:tests=[(H*L,A('.0123')),vals('.35 .028'),vals('.45 .277')]
    if idx==4:tests=[(H*L,A('.0066')),vals('.37 .0085'),vals('.40 .028'),vals('.45 .277')]
    slacks=[]
    for x,c in tests:
        v=x*x*(7*x*x/8).exp()/12
        D=(4+2*x*x)*v-8*v*v
        slacks.append(x*(A('2.08')-c-D)-goal)
    assert min(slacks)>A('.0002')
    print('slope',num(L),'minimum slack',num(min(slacks)))
