"""Rounding-sensitive bridges from the fifth departure to the sixth branch.
Physical and compact error inequalities are inputs. The force and price
decisions are recomputed by a positive continued fraction and finite differences.
"""
from bounds import *

# H70/H72. The corrected free-side proof must use the full width.
def loss(w,x,V,r,L):
    B=r*(w+R('.607'))*exp(w*w/2)
    D=r*(w+R('1.607'))*exp(((1+x)**2+V)/2)
    J=(4+2*w*w)*V*exp(V/2+w*x)
    I=4*(1+1/(L*L-1))*Q(L)+w*(4+w*L)*phi(L)
    polys=(2,5*w,4+2*w*w,2*w)
    G=sum(c*L**(k+1)*(R(1)/(k+1)+(exp(L*x)-1)/(k+2)) for k,c in enumerate(polys))
    G+=(4+2*w+D)*(w+R('1.607'))*exp(x)
    return J+2*w*B+B**2/2+I+r*phi0*exp((x*x+V)/2)*G
def odds(h):
    qlater=q(R('43.98')+R(h))
    return qlater/(q('40.52')-qlater)
a,twoa,h=row('.04 .08 2.08')
r=R('1.4e-6')
C=R('5.10')
assert a*R('.263')/R('.303')>R('.0344')
assert R('.0344')*C**2>R('.092')+a*R('4.34')**2
assert odds('4.15')<r and q('43.98')/q('40.52')<R('.019')
for u in row('.59 .255'):
    w=u+R('.59')
    V=u*u/4+R('.019')*(R('.097')*u+R('.019'))
    assert h-R('.00087')-loss(w,u+R('.002'),V,odds('2.2'),R('3.25'))-twoa*C/u>R('.078')
assert h-R('.00087')-loss(w,w,V,odds('2.2'),R('3.25'))-twoa/R('.047')>R('.078')
for slope,z in [row('.047 .37234'),row('.03854 .00080390')]:
    w=slope*(C+R('4.4'))
    V=(slope*R('.625'))**2
    assert w<R('.46') and 25/R('40.09')<R('.625')
    assert h-R('.00001')-loss(w,w,V,r,R('4.3'))-twoa/slope>z
assert w<R('.367')
b=R('3.30')
Z=sqrt(R('.37')**2-2*log('1e-17'))
assert q('40.76')-q('48.13')>R('1e-17')
M=[Q(b),phi(b)]
for k in (2,3,4):M.append((k-1)*M[k-2]+b**(k-1)*phi(b))
E=R('.155')+a*slope*C*C
top=2+(b*b-1)*E+2*sum(c*(M[i+2]-b*b*M[i]) for i,c in enumerate([Z*Z,4*Z,4]))
assert twoa/(twoa+top)>R('.0176')
w,V=row('.69 .00084')
assert R('.000817')+R('.000035')*R('.65')**2<V
assert twoa/(h-R('.00174')-(4+2*w*w)*V*exp(V/2+w*w))<R('.03865')
print("PASS completed fifth and sixth slopes using full width")

# Half moments G_j(x) = integral_0^infinity t^j exp(-xt-t^2/2) dt, j=0,1,2.
# Use the ratios directly, without subtracting nearly equal Gaussian moments.
def half(x):
    assert x>0
    r=hull(0,181/x)
    for k in range(180,1,-1):r=k/(x+r)
    s=1/(x+r)
    m=1/(x+s)
    return m,m*s,m*s*r
for z,b0 in [row('1 .62'),row('2 1.031'),row('3 1.24')]:
    assert 4*sqrt(z)*half(sqrt(z))[0]-2>b0
assert R('1.24')-4*R('.225')+twoa>=R('.42')
assert R('.092')+twoa*R('4.85')*R('.34')<R('.225')
# Inputs to H73. Earlier groups and true later ray.
loM=R('6.5e-11')
assert q('31.979')-q('40.09')>loM and q('40.09')/loM<R('.000009')
assert R('9.02546627')-R('.01051')-R('.000035')>R('9.0149')
assert R('9.02546627')+R('.01051')<R('9.0360')
assert r*(twoa*(R('4.40')+25/R('48.13'))+R('.155')/R('4.15'))<R('6.1e-7')
assert a*R('.03854')*R('.61')**2+R('1e-9')<R('.00061')
assert 30*(R('7.80')+R('8.07')+12)**3*exp(-R('7.80')*R('8.07'))/loM<R('1e-9')
assert R('8.2e-6')+R('1e-9')<R('9e-6')
# The positive polynomial factors divided by exp(16v) decrease on v>=0.
assert 1/R('2.15')+2/R('.90')<16
assert R('1.048')/R('.19')*R('2.15')*(R('.90')**2+R('.020'))<20
assert 1/R('1.15')+1/R('.90')<16
assert 2*R('1.048')*R('1.001')*R('1.15')*R('.90')<4

# Positive-side and negative-side moments at the crossing y=d/2+L/d.
# Integrate 1/(1+exp(-dt)) via a sum of positive powers of (1-exp(-dt))/2.
# Compute the moments of those powers by successive differences, with an
# upper loss factor of 1/(1-2^-20) applied separately on each half.
def side(x,d,n=20):
    data=[half(x+i*d) for i in range(n)]
    v=(R(0),)*3
    for i in range(n):
        assert all(t>0 for t in data[0])
        v=tuple(u+t/2**(i+1) for u,t in zip(v,data[0],strict=True))
        data=[tuple(l-r for l,r in zip(s,t,strict=True)) for s,t in zip(data,data[1:])]
    return tuple(hull(t,t*2**n/(2**n-1)) for t in v)
def binary(d,L):
    x=d/2-L/d
    m=side(x,d)
    p=side(d-x,d)
    v0,v1,v2=[p[i]+(-1)**i*m[i] for i in range(3)]
    w=d*d*phi(x)
    # Differentiate after translating by the crossing and setting u=d*t.
    F=w*((x*(d-x)-1)*v0-2*L/d*v1-v2)/d
    E=w*((d-x)*v0+v1)/d
    return F,E
def m0(x):return 25*gamma(x)/q(x)-x
T0,T1,u0,u1=row('40.09 40.76 35.894 35.906023')
bb=log(q('31.979')-q(T0))
bt=log(q('31.966'))+r
assert bb-log(q(T0))>R('11.70') and bt-log(q(T1))<R('13.20')
assert T0-u1>R('4.18') and T1-u0<R('4.87')
assert m0(T0)<R('.61') and m0(T1)-R('.0000147')>R('.596')
assert T1/25+1/T1<R('1.66')
D,L=row('8.07 13.20')
J=D/4-1/D-(L*L+pi*pi)/D**3
H=R('.25')+1/D**2+3*(L*L+pi*pi)/D**4
I0=1/D**2
K=sqrt(H*I0)
S=R('.5')-L/D**2
assert J>R('1.54') and H<R('.40') and I0<R('.016') and K<R('.08') and S>R('.29')
assert J-H/J>R('1.27') and S-K/J>0 and R('.5')+K/J<R('.56')
assert R('.56')*R('1.66')<R('1.27')
assert (twoa*(R('9.50')-R('4.18')-R('.596'))+R('1e-6'))/R('.99849')<R('.39')
assert (R('1.0081')-R('.99849'))*R('.39')+R('1e-6')<twoa*R('.596')
assert R('.0192')+2*twoa*(R('.01')+twoa*R('.40'))/R('.84')<R('.028')
assert R('1.0081')*R('.266')*R('.39')*R('1.66')/R('1.54')+R('.028')<twoa*R('4.18')
print("PASS scalar error joins, curvature and ordered derivative bounds")
# Test the original signed margins with a shorter (20 instead of 26) expansion.
def decision(at,spacing,sign,other,margin,price=None):
    x,d=R(at),R(spacing)
    if sign<0:
        u=u1 if other else u0
        L=bb-log(q(x))
        alpha,eta,eps,nu,delta=row('.99849 .9977 -1e-6 -.00061 -.0000147')
    else:
        u=u0 if other else u1
        L=bt-log(q(x))
        alpha,eta,eps,nu,delta=row('1.00949 1.0081 1e-6 .000009 0')
    F,E=binary(d,L)
    z=x-u
    H=twoa*(d-z-m0(x)-delta)-alpha*F-eps
    assert sign*H>R(margin), (at,spacing,H)
    if price is not None:
        h=z-R('4.47191')
        left=(R('.01945') if sign<0 else R('.0171')-(R('.010')+twoa*abs(h))**2/R('.84'))-R('.0192')*h
        right=a*d*(d-2*z)+eta*E+nu
        assert -sign*(right-left)>R(price), (at,spacing,right-left)
        assert twoa*(d-z)-eta*F>0
    print("PASS",at,spacing,"force sign",sign,"margin",margin,"price margin",price)
decision('40.09','8.07',-1,True,'.41')
decision('40.76','9.50',1,True,'.23')
decision('40.359','8.7007',-1,False,'.000027','.000584')
decision('40.386','8.7190',1,False,'.000046','.000432')
