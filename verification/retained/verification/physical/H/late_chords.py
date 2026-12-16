"""Independent Gaussian checks for the late continuation. Decimal inputs are exact."""
import os
if not __debug__ or not os.getenv("WITS_SHARED_SLOT_FD"): raise RuntimeError('supervised with assertions only')
import flint
from flint import arb as A,ctx
print("python-flint",flint.__version__)
ctx.prec=272
def a(x): return x if isinstance(x,A) else A(str(x))
def row(s): return tuple(map(a,s.split()))
pi=A.pi()
def phi(t):return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t):return (t/A(2).sqrt()).erfc()/2
def q(t):return Q(t/5)
def g(t):return phi(t/5)/5
def show(*arg):print(*[x.str(12) if isinstance(x,A) else x for x in arg])
def sigmoid(t):return 1/(1+(-t).exp())

print('H64. Fixed endpoint inequalities. Arb bits',ctx.prec)
# Input pressure at the fourth switch
u=a('.04')
def single(l,h,y,mn):
    l,h,y,mn=map(a,(l,h,y,mn))
    def amount(t):return (t-a('.24'))*sigmoid(a('8.659')+t*y-t*t/2)
    b=amount(l).min(amount(h))
    show('preliminary',l,h,b,b*b*Q(y))
    assert y*mn>1 and b>mn and mn*mn*Q(y)>a('.85')
assert a('.079')+u*a('4.39')**2<a('.85')
single(3.13,4.8,1,2.8)
single(4.8,5.7,1.6,4.3)
assert a('.17')-a('.079')>u*a('8.79')*a('.19')
assert (a('3.946')**2-a('.163')/u).sqrt()>a('3.39')
assert a('.038')*a('4.57')**2>a('.079')+u*(a('8.79')-a('4.57'))**2
v,b,Y=row('.0009 .24 7.30')
assert v*(v/2).exp()*(((b*Y).exp()-1)/b+b/2)<a('.018')
def J(q):return A(1) if q==1 else q*q*q.log()+(1-q*q)*(1-q).log()+q
B=a('8.659')
lev=row('.2 .4 .6 .8 1')
a0=-(A(4).log())
def lowerH(t):return t/2+(a0-B)/t
assert lowerH(a('5.7'))>a('1.087')
assert a('.2')*a('5.682')*a('1.087')>1
assert a('5.682')*a('1.087')/2>2
def price(beta):
    d=a('7.31')
    assert beta<B
    return (d-a('.018'))**2*Q(d/2+(beta-B)/d)
total=lev[0]**2*price(a0)
for lo,hi in zip(lev,lev[1:]):
    w=hi*hi-lo*lo
    beta=(J(hi)-J(lo))/w
    assert beta>a0
    total+=w*price(beta)
    show('logit mean',lo,hi,beta)
total-=a('7.292')**2*Q(A(5))
show('entry pressure',total)
assert total>a('.27027')
# One separated-side curvature estimate and both rows in K76
def narrowcost(K,W,l,t,E,k,ad,pp):
    K,W,l,t,E,k,ad,pp=map(a,(K,W,l,t,E,k,ad,pp));b=a('1.80')
    def Y(z):return K*sigmoid(K*(z-b))
    def P(z):return (K-2*W)*(z*z-1)-z**3-z
    assert a('2.4')**2*Q(a('1.5'))>a('.27')
    assert Y(b)>W+2*b/(b*b-1)
    val=(Y(b)-W)**2*(Q(b)-Q(a(2)))+(Y(a(2))-W)**2*Q(a(2))
    assert val>a('.27')
    assert K+2*W+1/(4*(K+2*W-1))<k*K and l**3+l<k*K
    def dP(z):return 2*(K-2*W)*z-3*z*z-1
    assert P(l)>0 and P(t)>0 and dP(l)>0 and dP(t)<0
    adv=phi(A(0))*Y(A(0))+k*K**2*(K*(K/2-b)).exp()*(Q(K-l)-Q(K))
    y,f=row('1.70 2.8')
    pay=Y(y)*P(y).min(P(f))*(Q(y)-Q(f))
    tail=K*phi(t)*(t**2+3-(K-2*W)*t+P(t)/t)
    u=K*(-K*b).exp()
    neg=phi(A(0))*(u*u/2+2*W*u)/K+W*u*(-2*K/W).exp()
    show('curvature',K,W,val,adv,pay,tail,neg,neg+tail)
    assert adv<ad and pay>pp and ad<pp and neg+tail<E
narrowcost(6.9,1.18,1.40,3.98,.00087,1.40,.112,.190)
narrowcost(6.9,.46,1.30,5.60,.00001,1.30,.058366,.4540)
narrowcost(5.6,.46,1.40,4.10,.00045,1.30,.147109,.1909)
for G,W,K in [('7.07','1.18','6.9'),('5.85','.46','5.60')]:
    assert a(G)-a(W)**2/(4*a(G))>a(K)
# One free side, no test of the outgoing gap in the curvature proof
s=a('35.06'); c=a('3.39')
def logmass(h):return (q(s-c)/q(s+h)-1).log()
assert q(s)/q(s-c)<a('.019') and a('.135')*25/s<a('.097')
assert 2*a('.097')**2<a('.019') and a('.019')*a('.097')<a('.002')
T=a('31.66')
var=25+g(T)/q(T)*25*(T-25*g(T)/q(T))
assert var<a('.546')
show('source variance',var)
assert (-logmass(a('2.2'))).exp()<a('.000386')
assert (-logmass(a('3.75'))).exp()<a('.000035')
assert 1/(q(T)/q(T+a('7.60'))-1)<a('.0000201')
assert (-A(1)/2).exp()<a('.607')
def loss(w,x,V,r,L):
    B=r*(w+a(.607))*(w*w/2).exp()
    D=r*(w+a(1.607))*(((1+x)**2+V)/2).exp()
    tail=4*(1+1/(L*L-1))*Q(L)+w*(4+w*L)*phi(L)
    j=(4+2*w*w)*V*(V/2+w*x).exp()
    aux=sum(y*L**(k+1)*(1/A(k+1)+((L*x).exp()-1)/(k+2))
            for k,y in enumerate([2,5*w,4+2*w*w,2*w]))
    extra=(4+2*w+D)*(w+a(1.607))*x.exp()
    C=2*w*B+B**2/2+tail+r*phi(A(0))*((x*x+V)/2).exp()*(aux+extra)
    return j,C
def broad(u,h,I):
    u,h=map(a,(u,h));w=u+h
    V=u*u/4+a(.019)*(a(.097)*u+a(.019))
    x=u+a(.002) if I else w
    j,C=loss(w,x,V,a('.000386'),a('2.85'))
    k=a('2.08')-a('.00087')-j-C
    t=a('.3656')/u if I else a('.08')/a('.047')
    show('broad',u,h,I,j,C,t,k-t)
    assert k>t
broad(.59,.59,True)
broad(.225,.59,True)
broad(.225,.59,False)
assert a('.047')*a('3.39')<a('.160') and a('.047')*a('4.4')<a('.207')

# The full test of an outgoing contact
assert (s+a('2.2'))**2-(s-c)**2>50*7
assert (1-(-a(7)).exp()).log()>-a('.01')
assert (a(38)**2-(s-c)**2)/50-a('2.94')*a('1.52')-a('.01')>a('4.30')
s1=sigmoid(a(1))**2
assert s1*(Q(a('1.60'))+a('1.60')*phi(a('1.60')))>a('.123')
assert s1*phi(a('1.60'))<a('.0595')
assert s1*Q(a('.55'))*a('2.953')**2>a('.9444')
assert a('.55')*a('2.953')*sigmoid(a(1))>1
for t in row('3.16 6.10'):
    for h in row('2.2 4.4'):
        m=t-a('.207'); d=t+a('.160')
        Y=d/2-(a('3.30')+a('1.52')*h)/d
        U=a('.17')+a('.04')*t*(2*h-t)
        diff=m*m*(a('.123')-a('.0595')*Y)-U
        show('outward tangent',t,h,Y,diff)
        assert diff>a('.2') and Y<3
assert a('.17')+a('.04')*a('8.04')*(a('7.5')-a('8.04'))<0
assert logmass(a('3.75'))>a('10.26')
assert g(a('38.81'))/q(a('38.81'))/(1-(-a('7.86')).exp())<a('1.59')
assert logmass(a('2.2'))>a('7.86')
assert a('.8')-a('.8').log()<a('1.024')
assert a('6.26')/2-(a('10.26')+a(4).log())/a('6.26')>a('1.26')
assert a('1.26')*a('.2')*a('5.893')>1
assert a('8.04')**2*Q(a('5.5'))<a('.000002')
assert a('10.26')-a('1.59')*a('1.55')-a('1.024')>a('6.77')
assert a('6.26')/2-a('9.236')/a('6.26')>a('1.65')
assert a('1.59')*(a('.5')-a('6.77')/a('8.20')**2+1/(a('6.26')*a('1.65')))<a('.80')
assert a('.08')*a('6.10')/(a('.170002')+a('.04')*a('6.10')*a('1.40'))>a('.90')
assert a('5.893')*a('1.65')/2>4
t=a('7.60');m=t-a('.207');d=t+a('.160')
H=d/2-a('9.236')/d
G=m*m*Q(H)
D=2*m*Q(H)-m*m*phi(H)*(1-H/d)
margin=G-t*D-a('.170002')-(D-a('.3'))**2/a('.16')
show('length tangent',H,G,D,margin)
assert margin>a('.0528')
# Final unconditional slope on either kind of endpoint
for p in row('.03866 .047'):
    for l,r in ((7.6,.000035),(8.97,.0000201)):
        w=a(l)*p;V=a('.546')*p*p
        j,C=loss(w,w,V,a(r),a('3.70'))
        slack=a('2.08')-a('.00087')-j-C-a('.08')/p
        show('narrow',p,l,r,j,C,slack)
        assert slack>a('.00067')
p=a('.03866')
assert p*a('8.97')<a('.347') and a('.546')*p*p<a('.000817')
assert p*25/T<a('.0313') and a('8.79')+a('.0313')<a('8.83')
assert a('9.392')+(1+a('.000035')).log()<a('9.45')
# Lower slope for the original statement
assert a('.17')+u*p*a('4.57')**2<a('.205')
assert q(a('32.52'))-q(a('38.81'))>a('1e-11')
assert (a('.354')**2-2*a('1e-11').log()).sqrt()<a('7.25')
b=a('3.30')
M=[Q(b),phi(b)]
for i in range(2,5):M.append((i-1)*M[i-2]+b**(i-1)*phi(b))
top=2+(b*b-1)*a('.205')+2*sum(y*(M[i+2]-b*b*M[i]) for i,y in enumerate([a('7.25')**2,29,4]))
show('curvature upper',top)
assert top<a('4.429') and a('.08')/(a('.08')+top)>a('.0177')
print('PASS. Fifth branch, analytic occupations and arbitrary outward continuation.')
