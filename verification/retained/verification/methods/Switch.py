"""Conditional binary decisions. Invoke with the shared supervisor."""
import os
from flint import arb as A, ctx
assert __debug__
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
ctx.prec=320
def row(s): return tuple(A(x) for x in s.split())
def phi(t): return (-t*t/2).exp()/(2*A.pi()).sqrt()
def tail(t): return (t/A(2).sqrt()).erfc()/2
def q(t): return tail(t/5)
def hazard(t):return phi(t/5)/(5*q(t))
def m(t):return 25*hazard(t)-t
def out(name,*vs):print(name,' '.join(v.str(12) for v in vs),flush=True)
from Binary import binary
extended=os.environ.get('SIGNALING_EXTENDED')=='1'
a,c=row('.04 .08')
d,r=A(7),A(1)/4
assert A(1)/4-r**2-2/d**2>1/d
assert A(1)/4+4/d**2+3*r**2<A(9)/16
assert d>4 and A(18)/49<A(1)/2
assert 13*8>98  # 13/98 + 2r - 10r^2 > 0 at both endpoints
assert d*d/4>10 and A('8.07')**2/4>A('13.20')
assert hazard(A(41))<2 and m(A(41))>A('.55')
assert c*A('.55')-A('.00030')>0 and A('3.73')>A('.219')
assert 7*A('.9978')>6*A('1.009')
print('PASS binary motion at fixed L-d^2/7 and physical force condition')
# Each row uses one correlated force and price evaluation.
def decision(d,z,L,M,alpha,eta,rho,nu,B,s,hmargin,cmargin):
    F,E=binary(d,L)
    H=c*(d-z-M)-alpha*F-rho
    cutoff=B-a*d*(d-2*z)-nu
    G=eta*E-cutoff
    assert s*H>A(hmargin)*A('1e-6') and -s*G>A(cmargin)*A('1e-6')
    if s<0:
        slack=c*(d-z)-6*eta*F/7
        out('lower-test derivative margin from this same evaluation',slack)
        assert slack>A('.08')
    out('D,C in millionths and eta E cutoff',H*10**6,G*10**6,cutoff)
    return cutoff
# The two tests use the same reference x0=u+Z on each wing.
u0,u1,Z,L=row('27.824 27.828 4.1464 9.0255')
x0,x1=u0+Z,u1+Z
b0,j0,r,e=row('.002 .0013 .000015 1e-11')
width=A('.013')
assert A('4.121')<Z-width<Z+width<A('4.172')
assert hazard(x1+width)<A('1.31') and q(x1+width)/(1+r)>A('6.5e-11')
assert A('.747')<m(x1+width)-A('8.65')*r<m(x0-width)<A('.749')
assert A('.7476')<m(x1)<m(x0)<A('.7478')
assert A('8.990')<L-b0-A('1.31')*width<L+b0+A('1.31')*width+r<A('9.061')
# Measured fifth moments. The stronger variance for the separate error
# follows from the original quantile estimate, including truncation.
p=A('.03866')
scale=25*p/A('31.66')
assert scale<A('.0313') and scale**2<A('.000981') and 9*scale**4<A('.000009')
assert 3*scale**3<A('.000094') and A('.0313')**3/4<A('.000008')
assert p*A('8.65')<A('.34') and A('.546')*p**2<A('.000817')
assert A('8.054')-A('4.172')>A('3.88')
assert A('8.054')-A('.0313')>8
print('PASS fifth physical ranges, measured cut, moments, excess and log odds')
# Both comparisons use the offset from the fourth mean.
r0=A('.000035')
assert A('.73')<m(A('32.52'))-9*r0<m(A('31.66'))<A('.76')
assert A('.00037')+e<a*A('.018')*A('.73')**2
assert a*A('.03866')*A('.76')**2+e<A('.00090')
assert A('31.66')-A('27.90')>A('3.73') and hazard(A('32.52'))<A('1.34')
assert A('31.89')<A('27.75')+Z<A('27.90')+Z<A('32.05')
assert 0<L-A('.028')-A('1.34')*(A('32.05')-A('31.66'))
assert L+A('.028')+r0+A('1.34')*(A('32.52')-A('31.89'))<10
assert A('.745')<m(A('32.05'))<m(A('31.89'))<A('.751')
def fifth(late):
    if not late:
        left,right,h,rad=row('8.054 8.094 .013 .046')
        b,j,R=row('.028 .0017 .000035')
        assert b+R+A('1.34')*h<rad
        assert A('31.66')<A('31.89')-h<A('32.05')+h<A('32.52')
        assert A('7.2')<left<right<A('8.9')
        alpha=eta=row('.999 1.008')
        excess=row('.745 .751')
        margin='300'
    else:
        left,right,h,rad=row('8.0707 8.0773 .004 .0075')
        b,j,R=b0,j0,r
        assert b+R+A('1.31')*h<rad and h<width
        assert A('8.054')<left<right<A('8.094')
        alpha=row('1.0023 1.0048')
        eta=row('1.0019 1.0041')
        excess=row('.7476 .7478')
        margin='10'
    assert c*(A('8.65')+A('4.65')+25/A('38.81'))+A('.17')/A('3.75')<A('1.195')
    assert A('1.195')*R+e<A('1.2')*R and e>0
    cost=A('.000004')+3*R
    rho=(-A('1.2')*R,e)
    nu=(-j-A('.00090'),j+cost-A('.00037'))
    # At the lower test T<x0 and m0(T)>m0(x0), with both signs
    # reversed at the upper test. Use the same odds bounds on each row.
    assert h>0 and left>A('7.2') and Z-h>A('3.73') and 0<L-rad<L+rad<10
    for i,(s,d) in enumerate([(-1,left),(1,right)]):
        B=A('.0185')-A('.01752')*s*h
        if extended: decision(d,Z+s*h,L+s*rad,excess[i],alpha[i],eta[i],rho[i],nu[i],B,s,margin,margin)
    return left,right,h,rad
fifth(False)
d1,d2,shift,radius=fifth(True)
assert A('.0023')+shift<A('.0064')
assert A('31.966')<x0-shift<x1+shift<A('31.979')
assert A('35.894')<u0+d1<u1+d2<A('35.906')
assert d2-Z+shift<A('3.94')
assert d1-A('.24')>A('7.80') and d1+A('7.3105')>A('15.1')
assert A('9.0149')<L-radius<L+radius<A('9.0360')
# The occupation data already give the fifth risk bounds in OnePoint.py.
if extended:
    # E decreases in d and increases in the log odds.
    floor=A('1.0019')*binary(d2,L-radius)[1]-e
    ceil=A('1.0041')*binary(d1,L+radius)[1]+A('.000004')+3*r+e
    assert floor>A('.08880') and ceil<A('.09084')
    out('fifth risk bounds',floor,ceil)
    print('PASS fifth force, price and risk on the smaller rectangle')
Mlo,Mhi=q(A('31.979'))-q(A('40.09')),q(A('31.966'))
Rlo,Rhi,r6=row('40.09 40.76 .0000014')
assert Mlo>A('6.5e-11') and q(Rhi)/(1+r6)>A('1e-17')
assert q(Rlo)/Mlo<A('.000009') and m(Rlo)<A('.61')
assert A('11.70')<(Mlo/q(Rlo)).log()<(Mhi/q(Rhi)).log()+r6<A('13.20')
assert A('35.894')+A('8.10')>A('35.906')+A('8.07')
assert A('35.906')+A('8.07')<A('44.5947')<A('44.625')<A('35.894')+A('9.50')
assert A('3.88')<A('44.5947')-A('40.386')<A('44.625')-A('40.359')<A('4.27')
print('PASS sixth mass, log odds and interval inputs')
# One separate-risk comparison at the mean and on [0,.34].
def ray_error():
    L,V,h,t,ray,rowgap=row('6 .00084 .37 .34 .000009 8.09')
    def scale(y):
        return V*((V+h*h)/2+y*h).exp()*(1+y*y).sqrt()
    def remainder(y):
        return 3*((L+y)*phi(L-y)+(1+y*y)*tail(L-y))
    # Above L use (y+R)(R+t)<3 y^2 where R^2 <= y^2 + V + 2 log(1+r).
    bound=(1+(V+2*A('.000035'))/L**2).sqrt()
    assert (1+bound)*(bound+t/L)<3
    zero=A(0)
    assert scale(zero)<A('.00090') and remainder(zero)<A('.00000012')
    # z phi((z-L)_+) peaks below L+1/L.
    assert (V/2).exp()*(L+1/L)*phi(zero)<A('2.5')
    assert A('1.2')*(A('1.5')*A('.00090')**2+A('.00000012'))<A('.000002')
    assert 12*25==3*10*10
    assert rowgap>L+t and rowgap-L>1/rowgap and t<L
    remote=ray*(V/2+rowgap*t).exp()*rowgap*phi(rowgap+t-L)
    assert remote+remainder(t)<A('.000025') and scale(t)<A('.0011')
    assert (A('.006')-A('.0011'))*A('.006')>A('.000025')
    for point,limit in [row('.34 .00078'),row('.24 .00056')]:
        assert A('.0011')*(2*point+A('.006'))+A('.000025')<limit
    out('separate risk scale at zero and .34, two tails, remote term',
        scale(zero),scale(t),remainder(zero),remainder(t),remote)
    assert A('.000002')+3*A('.0000014')+A('1e-11')<A('.000009')
    print('PASS centered and displaced ray comparison')
ray_error()

# CompactPrice.py encloses the multiplier on this entire displaced rectangle.
def inner_price():
    d0,d1,L0,L1,t,eta=row('8.070 8.079023 9.0149 9.0360 .24 1.005')
    assert d0>7 and 0<L0-d1*A('.34')<L1<d0*d0/4
    assert A('1.0015')-10*A('.000009')>1 and A('1.0049')+10*A('.000009')<eta
    assert A('.00078')+A('1e-11')<A('.00079') and A('.00056')+A('1e-11')<A('.00057')
    def price(d,L,z,e):
        f,F,E=binary(d,L-d*t,True)
        J=E+2*t*f/d
        K=A('1.04')*t*t-c*z*t+e*J
        derivative=A('2.08')*t-c*z-e*(F+2*t*(f-E))
        out('binary inward price, derivative, excess',K,derivative,J)
        return K,derivative
    low,deriv=price(d1,L0,A('4.48'),A(1))
    high,_=price(d0,L1,A('4.465'),eta)
    assert low>A('.01744') and abs(deriv)<A('.008') and high<A('.01915')
    lower=A('.01744')-A('.008')**2/4-A('.00079')
    upper=A('.01915')+A('.00057')
    assert lower>A('.0165') and upper<A('.01988')
    out('displaced price lower and upper',lower,upper)
    print('PASS sixth inner price using the shifted compact correction')
inner_price()

def six(s):
    low=(s<0)
    if low:
        w,x,u,alpha,eta,rho,nu=row('44.5947 40.359 35.894 .9985 .9978 -.0000017 -.00061')
        lg=((q(A('31.979'))-q(A('40.09')))/q(x)).log()
    else:
        w,x,u,alpha,eta,rho,nu=row('44.625 40.386 35.906 1.009 1.0072 1e-11 .000009')
        lg=(q(A('31.966'))/q(x)).log()+A('.0000014')
    d,z=w-u,x-u
    # Apply the two prices only after taking the parameter endpoints.
    # Both test displacements now coincide with the two price arguments.
    if not low:assert 40386-35906==4480
    B=A('.01988') if low else A('.0165')
    assert d>A('8.07') and z>A('4.18') and A('11.70')<lg<A('13.20')
    if extended: decision(d,z,lg,m(x),alpha,eta,rho,nu,B,s,'30' if low else '180','290' if low else '190')
six(-1);six(1)
assert A('40.09')-A('35.906')>A('4.18') and A('40.76')-A('35.894')<A('4.87')
print('PASS sixth test ranges')
l,p,j=row('.018 .039 .016')
assert A(25)/A('31.66')<A('.79') and A('.79')*A(-4).exp()<j
assert A('31.66')*A('3.39')/25>4
nlo=(l*(A('3.88')-A('.79'))-(p-l)*j)/(1-l)
nhi=(p*(A('4.27')-A('.55'))+(p-l)*j)/(1-p)
out('center offset',nlo,nhi)
assert A('.056')<nlo<nhi<A('.152')
assert A('3.88')<A('8.054')-Z-A('.013')<A('8.094')-Z+A('.013')<A('3.976')
assert A('3.88')+nlo+A('3.75')>A('7.68')
ratio=q(A('39.54'))/(q(A('31.86'))-q(A('39.54')))
assert ratio<A('.000015')
assert (A('31.86')+25/A('31.86'))/A('39.54')<A('.83')
assert A('.83')/(20**3*A('6.95')-A('.83'))<A('.000015')
assert A('44.5947')+nlo+A('4.15')>A('48.80')
assert A('44.625')+nhi+A('4.40')<A('49.18')
ratio6=q(A('48.80'))/(q(A('40.386'))-q(A('48.80')))
assert ratio6<A('2.56e-7')
out('final upper tail ratios',ratio,ratio6)
print('PASS common center bounds and early 39.50 coverage')

ray=A('.0000014')
assert c*(A('9.50')+A('4.40')+25/A('47.91'))+A('.17')/A('4.15')<A('1.195')
assert A('1e-11')+ray*A('1.2')<A('.0000017')
if extended:
    # Check loss coefficients at fixed analytic test arguments.
    def loss(p,v,r,W,L,delta):
        V=p*p*v
        J=(4+2*W**2)*V*(V/2+W**2).exp()
        B=r*(W+A('.607'))*(W**2/2).exp()
        Z=r*(W+A('1.607'))*(((1+W)**2+V)/2).exp()
        u=L*W
        G=sum(a*L**(i+1)*(A(1)/(i+1)+u/(i+2)+(u.exp()-1-u)/(i+3))
              for i,a in enumerate((A(2),5*W,4+2*W*W,2*W)))
        base=delta+4*(1+1/(L*L-1))*tail(L)+W*(4+W*L)*phi(L)
        other=2*W*B+B*B/2+r*phi(A(0))*((W*W+V)/2).exp()*((4+2*W+Z)*(W+A('1.607'))*W.exp()+G)
        return J,base,other/r
    pstar,v,r,L,delta,D=row('.0403 .546 .000386 2.5 .00087 9.50')
    for p,w,Ju,Cu,Fu in [
        row('.274 1.18 1.143 .508 1.95'),
        (A('1.18')/D,*row('1.18 .236 .508 1.39')),
        row('.0403 .38285 .00441 .08408 2.074')]:
        J,b,K=loss(p,v,r,w,L,delta)
        T=c/p+J+b+r*K
        out('preliminary p,J,C+delta,total',p,J,b+r*K,T)
        assert J<Ju and b+r*K<Cu and T<Fu<A('2.08')
    r,L,delta=row('.000035 3.75 .00001')
    J,b,K=loss(pstar,v,r,D*pstar,L,delta)
    J0,b0,K0=loss(pstar,v,r,A('7.74')*pstar,L,delta)
    out('curvature J/v,base,K(7.74),K(9.50)',J/v,b,K0,K)
    assert J/v<A('.0081') and b<A('.00113') and K0<135 and K<187
    for h,t in [(A('3.75'),A('35.06')),(A('4.15'),A('43.76'))]:
        is5=h<A('4')
        var,odds,target,center,c0,C,p0=row('.546 .000035 .03866 35.06 3.39 4.57 .17' if is5 else '.357 .0000014 .03854 43.76 3.59 5.10 .155')
        start=A('31.66' if is5 else '40.09')
        assert 25-start*m(start)-m(start)**2<var
        assert q(center+h)/(q(center-c0)-q(center+h))<odds
        assert q(center+A('2.20'))/(q(center-c0)-q(center+A('2.20')))<A('.000386')
        upper=c/(A('2.08')-A('.00113')-A('.0081')*var-135*odds)
        out('post-length slope upper',upper)
        assert upper<target
        assert p0+a*target*C*C<A('.203')
        assert (C+A('4.40'))*target<A('.37')
    print('PASS common pre- and post-length slope envelopes')
if extended:
    # Length bounds with the same two Gaussian tangents.
    y=A('.78');b=A('.44')
    logit=(b/(1-b)).log()
    assert 1-b-(1-b).log()<A('1.14') and y*b*(A('3.16')-A('.17'))>1
    assert y+(A('1.14')-logit)/A('3.16')<A('1.22')
    assert A('.0403')*A('4.15')<A('.17')
    assert (A('47.91')/25+1/A('47.91'))*(1+A('.000386'))<2
    assert A('3.16')**2*tail(A('3.16'))<A('.008')
    assert A('8.8')**2*tail(A('5.4'))<A('.00001')
    assert A('2.99')**2*tail(A('1.22'))-A('.008')>A('.96')>A('.17')+a*A('4.15')**2
    def tang(t):return (A('.06590'),A('.02406')) if t==0 else (A('.0259856'),A('.0083697'))
    for j0,num in enumerate(['2.37','2.78']):
        z=A(num);A0,c1=tang(j0)
        assert tail(z)+z*phi(z)>A0 and phi(z)<c1 and 2*c1+A('.0115')/A('3.16')<c
    for h,B,od,td,tu,ab,bc,cd,de in [
       row('3.75 10.26 .000035 7.30 8.04 .0935 .0386 .0228 .0609'),
       row('4.15 13.47 .0000014 7.90 8.80 .1997 .0289 .0024 .0024')]:
        assert od<(-B).exp() and A('.17')+a*tu*(2*h-tu)<0
        for z0,left,right,loss,n1,n2 in [(0,A('3.16'),td,A('.008'),ab,bc),(1,td,tu,A('.00001'),cd,de)]:
            k0,c1=tang(z0)
            def gap(t):
                k=t-A('.17');D=t+A('.17');H=D/2+(A('1.14')-B)/D
                return k*k*(k0-c1*H)-loss-A('.17')-a*t*(2*h-t)
            out('length h,tangent,left,right',h,A(z0),gap(left),gap(right))
            assert gap(left)>n1 and gap(right)>n2
    print('PASS both lengths on the two fixed tangents')
