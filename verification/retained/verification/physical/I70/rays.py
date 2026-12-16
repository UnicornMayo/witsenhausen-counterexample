"""Sufficient constant substitutions through occupation of label 6.
Uses the comparison inequalities in the physical supplement with conservative
constants. All half moments use positive ratios and signed differences.
"""
from rank import *
def triple(d,L):
    assert d>0 and d*d>2*L
    x=d/2-L/d
    m,p=side(x,d),side(d-x,d)
    v0,v1,v2=[p[i]+(-1)**i*m[i] for i in range(3)]
    f=d*d*phi(x)*v0
    D=(1-x*(d-x)+2*L/d*v1/v0+v2/v0)/d
    B=(x-v1/v0)/d
    assert f>0 and D<0 and 0<B<R('.5')
    return f,D,B
def far(j,t):
    C=1/q(t)
    z=j/2-log(C)/j
    assert j-z>3 and z>3
    return j*j*C*q(5*(j-z))+((j-2*z)**2+4)*q(5*z)+4*(j-z)*phi(z)
def positive(t,u,k):
    assert u>=0 and k in (1,2)
    v=m0(t+u)
    return q(t+u)/q(t)*(v if k==1 else 25-(t+u)*v)

# A branch cannot persist through v+4.85. Use the more conservative
# comparison at y=.65 obtained by dropping the negative tail term.
l,t1,t2,z,d,w,wl,V,r,j,F,h=row('31.964 40.74 40.76 4.85 8.90 .347 .0313 .000817 .000035 7.80 6.5 .65')
B=log(q(l)/q(t2))
f,D,G=triple(d,B)
assert h<d/2+B/d and d/2+B/d+4/d<F
delta=V*(exp(F*w)-1-F*w)/w**2+r*exp(F*h)
price=f*(1+G*delta)+(d+wl)**2*q(5*(d-h))+far(d+j,t2)
motion=a*((d-z)**2-2*(d-z)*m0(t2)+25-t1*m0(t1))
old=a*(z*z-R('.03866')*(t2-l)**2)+R('.087')-twoa*h*(z-R('4.4')-R('.034'))
assert old>R('.8866') and sqrt(old)>R('.2')*m0(t1)
saving=(sqrt(old)-R('.2')*m0(t1))**2-price-motion
assert saving>R('.0464')
print("PASS fifth persistence excluded at the printed .0464 margin")

# The completed fifth mean shifts by at most .00002275.
l1,l2,u1,u2,z1,z2,p,W,tmin,D1,D2,j,V,M3,M4,w,wl,F=row('31.966 31.979 35.894 35.906023 4.19997 4.85 .155 9.439 7.86 11.85 13.70 7.80 .000981 .000094 .000009 .34 .0313 6.5')
assert R('4.20')-R('.00002275')>z1 and R('7.87')-R('.00002275')>tmin
assert W+R('.00002275')<R('9.44')
assert R('.31')*(2*R('.53')**2-2*R('.53')**4/3)>p
assert (R('.31')-R('.052'))*(2-2*R('.53')**2/3)>R('.46')
assert ((4-w/2)**2-1)/2>R('6.5') and R('6.5')*(1-w)>4
assert (16*(1-(4*wl+wl*wl/2)/3)-1)/2>R('6.5')
assert (exp(4*w)-1)*exp(V/2)/w<9
assert R('6.5')/(1+R('6.5')*V)>6
assert tmin*tmin>2*D2 and tmin/2>D1/tmin
rstar=2*Q(tmin-4)/Q(tmin/2-D1/tmin)
kappa=R('.5')-D2/tmin**2-2/tmin
assert kappa>0 and (1-rstar)*6*kappa-rstar*(R('.5')+18/tmin)>R('.099')
# No trigonometric moment needed. f_L/f <= 1/2 and the undamped
# logit-square moment <= 16 suffice for the positive occupation test.
lambda0=R('.19')
b0=1/(25+1/R('.46'))
def chi(d,L):return R('.25')+1/d**2+3*(L**2+16)/d**4
theta=F*w
err=V*F**2/2+M3*F**3/6+M4*(exp(theta)-1-theta-theta**2/2-theta**3/6)/w**4
for i in range(4):
    x=z1+(z2-z1)*i/4
    X=z1+(z2-z1)*(i+1)/4
    t,T=u1+x,u2+X
    L,H=log(q(l2)/q(t)-1),log(q(l1)/q(T)-1)
    mu,h=(H+L)/2,(H-L)/2
    shift=(x+X-z1-z2)/2
    d=R('8.73')+R('.42')*shift
    s=R('8.60')+R('.375')*shift
    eta=R('.61')-R('.132')*shift
    assert 0<eta<1 and h>0 and L>D1 and H-log(eta)<D2
    dmin,dmax=d-lambda0*h,d+lambda0*h
    assert dmin**2>2*H and dmin/2>w and dmax/2+H/dmax+4/dmin<F
    f,D,B=triple(d,mu)
    new=(1+err/2)*f*exp(h*abs(lambda0*D+B))+(dmax+wl)**2*q(5*(dmin-w))+far(dmin+j,T)
    r=-2/triple(s,mu-log(eta))[1]
    t0=tmin-2*lambda0*h
    Gamma=1/(r*r+2*r*(s+lambda0*h-t0)/3)-chi(t0,D2)/2
    assert r>0 and Gamma>0 and s-lambda0*h>tmin
    costs=[]
    for v in (-h,h):
        f1,j1,_=triple(s+lambda0*v,mu+v-log(eta))
        costs.append(f1*exp(-(j1+2/r)**2/(4*Gamma)))
    g=I(min(q0.l for q0 in costs),min(q0.h for q0 in costs))
    alpha=1/(25+r*r/(eta*g))
    A,_,j2=triple(W,mu)
    fmax=triple(W,H)[0]
    slope=(W/4-1/W)*fmax
    assert fmax<R('.052') and 0<alpha<b0
    k=W/4-1/W-(H**2+16)/W**3
    assert k>0 and k*k>chi(W,H) and R('.5')-H/W**2>1/W
    # The old lower is a minimum of two pieces. Bound its hinge via
    # a tangent before taking the two normal excess moments.
    table=[]
    for z in [x,X]:
        for v in [-h,h]:
            M=s+r+lambda0*v-z
            N=W-z
            d0=d+lambda0*v-z
            h0=R('1.5')
            q0=(1-eta)*p
            a0=A*(1+j2*v)
            y=q0+alpha*(M-h0)**2-a0-b0*(N-h0)**2
            m=2*(b0*(N-h0)-alpha*(M-h0))
            assert m>0 and M>0 and N-slope/(2*b0)>0
            hinge=h0-y/m
            assert hinge>0 or hinge<0
            debit=m*(positive(t,hinge,1) if hinge>0 else m0(t)-hinge)
            debit+=alpha*positive(t,M,2)+b0*positive(t,N-slope/(2*b0),2)
            # Interval both signs of the true excess mean.
            old=q0+alpha*M*M-a*d0*d0+(twoa*d0-2*alpha*M)*hull(m0(T),m0(t))-(a-alpha)*(25-t*m0(t))
            table.append(old-debit-new)
    assert all(v>R('.00054') for v in table)
    print("sixth occupation cell",i+1,"lower in millionths",min(v.l for v in table)//10**(places-6))
print("PASS sixth occupation without sharp tan or pi^2 correction")
