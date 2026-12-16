"""Independent corrected phase prices for thirteen panels, including the
uniform lower chord. See phase13.md for the error analysis. Run with the
extracted certificate as sole argument. Python 3.12 and python-flint 0.9.0.
"""
from flint import arb as A, arb_mat as Matrix, ctx
from pathlib import Path
from math import comb
import sys,json

if not __debug__:
    raise RuntimeError('Assertions required')
ctx.prec=208
data=Path(sys.argv[1])/'retained/verification/price/I67/data'
base=json.loads((data/'base.json').read_bytes())
motion=json.loads((data/'motion.json').read_bytes())
U=[[A(c) for c in row['coefficients']] for row in base['pieces'][9:16]]
V=[[A(c) for c in row] for row in motion['cs'][:7]]
X=[A(c) for c in base['cuts'][10:17]]
Y=[A(c) for c in motion['cuts'][:6]]+[A(0)]
t=A('48.78')
ratio=(t-X[5])/(X[6]-X[5])
assert 0<ratio<1
X[6]=t
assert all(c==0 for c in U[0][::2]+V[0][1::2])
B=A('.000247')
rho=500
bmax=A('.062')
assert B*(rho+A(1)/rho)/2<bmax
assert max(map(abs,Y))<A('1.34')
for j,(c,v) in enumerate(zip(U,V)):
    assert sum(map(abs,v))<A('1.4') and sum(map(abs,v[1:]))<A('.002')
    assert sum(map(abs,c[1:]))+bmax*sum(map(abs,v[1:])) < A('.15')
    assert abs(c[0])+bmax*abs(v[0])+A('.15')<45
    assert sum(6**k*abs(z) for k,z in enumerate(c[1:],1))+bmax*sum(
        6**k*abs(z) for k,z in enumerate(v[1:],1))<2
    if j>0:
        gap=c[0]-U[j-1][0]
        radius=bmax*abs(v[0]-V[j-1][0])
        assert A('6.35')<gap-radius and gap+radius<A('8.9')
    length=X[j]-X[j-1] if j else 2*X[0]
    width=bmax*abs(Y[j]-Y[j-1]) if j else A(0)
    assert A('6.5')<length-width and length+width<A('8.6')
    assert X[j]+bmax*Y[j]<49

norm=(2*A.pi()).rsqrt()
def phi(x):
    return norm*(-x*x/2).exp()
def tail(x):
    return (x/A(2).sqrt()).erfc()/2

# Independent, positive Fejer I rule, exact through degree n-1.
n=112
rule=[]
for j in range(n):
    theta=A(2*j+1)/(2*n)
    u=theta.cos_pi()
    w=(1-2*sum((2*k*theta).cos_pi()/(4*k*k-1) for k in range(1,n//2)))*2/n
    assert -1<u<1 and w>0
    rule.append((u,w))

# Values and antiderivatives, using the binomial formula.
def basis(x):
    p=[sum(comb(k,j)**2*((x-1)/2)**(k-j)*((x+1)/2)**j
           for j in range(k+1)) for k in range(20)]
    return p[:-1],[x]+[(p[k+1]-p[k-1])/(2*k+1) for k in range(1,19)]
def dot(c,p):
    return sum(u*v for u,v in zip(c,p))
def shapes(j,z):
    sign=1 if j>=0 else -1
    i=abs(j)
    y=sign*z
    v,dv=basis(y)
    if i==6:
        u,du=basis(ratio*(1+y)-1)
        du=[a/ratio for a in du]
    else:
        u,du=v,dv
    return sign*dot(U[i],u),dot(V[i],v),dot(U[i],du),sign*dot(V[i],dv)
keys=[A(-1)]+[u for u,w in rule]+[A(1)]
shape={j:[shapes(j,z) for z in keys] for j in range(-6,7)}

# For the discrete prior compute the MMSE report at the regular observation
# grid. Then integrate the first and second report moments back at each node.
rate=100
length=65
width=125
blocks=2*length*rate//width
assert blocks*width==2*length*rate
grid=[[A(width*i+k)/rate-length for k in range(width)] for i in range(blocks)]
weights=[[phi(y)/rate for y in row] for row in grid]
def estimate(m,s):
    left=[[(v*grid[i][0]-v*v/2).exp() for i in range(blocks)] for v in s]
    right=Matrix([[(v*j/rate).exp() for j in range(width)] for v in s])
    num=Matrix([[z*w*v for z in row] for row,w,v in zip(left,m,s)]).transpose()*right
    den=Matrix([[z*w for z in row] for row,w in zip(left,m)]).transpose()*right
    g=[[num[i,j]/den[i,j] for j in range(width)] for i in range(blocks)]
    assert all(abs(h)<45 for row in g for h in row)
    integrals=[]
    for k in (1,2):
        for l in (0,1):
            coeff=Matrix([[w*h**k*y**l for w,h,y in zip(wrow,grow,yrow)]
                           for wrow,grow,yrow in zip(weights,g,grid)])
            terms=right*coeff.transpose()
            integrals.append([sum(z*terms[i,j] for j,z in enumerate(row))
                              for i,row in enumerate(left)])
    a,ya,b,yb=integrals
    risk=[v*v-2*v*u+q for v,u,q in zip(s,a,b)]
    force=[2*(v-u)-2*v*(r-v*u)+d-v*q for v,u,q,r,d in zip(s,a,b,ya,yb)]
    return risk,force

def price(b):
    cuts=[-x+b*y for x,y in reversed(list(zip(X,Y)))]+[x+b*y for x,y in zip(X,Y)]
    m=[]; s=[]; x=[]; primitives=[]; traces=[]
    for j,(l,r) in enumerate(zip(cuts,cuts[1:]),-6):
        d=(r-l)/2
        loc=[f+b*g for f,g,p,q in shape[j]]
        prim=[d*(p+b*q) for f,g,p,q in shape[j]]
        traces.append((loc[0],loc[-1]))
        for k,(u,w) in enumerate(rule,1):
            h=l+d*(1+u)
            m.append(w*d*phi(h/5)/5)
            s.append(loc[k])
            x.append(h)
            primitives.append(tuple((prim[k]-prim[idx]+(edge**2-h**2)/2)*2/25
                                    for idx,edge in [(0,l),(-1,r)]))
    assert len(m)==13*n and sum(m)<2
    e,fp=estimate(m,s)
    c=[(h-v)**2/25+u for h,v,u in zip(x,s,e)]
    f=[2*(v-h)/25+u for h,v,u in zip(x,s,fp)]
    cost=dot(m,c)
    f2=dot(m,[z*z for z in f])
    r2=A(0)
    def mean(j,side):
        k=range(n*j,n*(j+1))
        val=sum(m[i]*(c[i]+primitives[i][side]) for i in k)/sum(m[i] for i in k)
        assert abs(val)<10000
        return val
    for j in range(12):
        jump=traces[j+1][0]-traces[j][1]
        assert jump>6
        W=5*phi(cuts[j+1]/5)/jump
        r2+=W*(mean(j,1)-mean(j+1,0))**2
    adjusted=cost-345*f2-A('31.25')*r2
    assert 0<f2<A('1e-20') and 0<r2<A('1e-22')
    print('b',b.str(10),'J',cost.str(35),'F^2',f2.str(10),'R^2',r2.str(10),
          'adjusted',adjusted.str(35))
    return adjusted

# The majorants and simplifications are justified in phase13.md.
err_unit=A(8)/4**n/(1-A(1)/4)
D1=13*10**6*err_unit
D2=13*10**13*err_unit
strip=A('.18')
omega=2*10**5/((2*A.pi()*strip*rate).exp()-1)+A('1e-72')
DF=182*(2*D1).sqrt()+D2.sqrt()+2*omega
DR=2160*(2*D1).sqrt()+2*A(12).sqrt()*(6*10**11*(10**6+5*10**4)*err_unit+omega)
d=D1+2*omega+345*(A('2e-10')+DF)*DF+A('31.25')*(A('2e-11')+DR)*DR+A('1e-60')
print('Node debit',d.str(12))
m=8
theta=[A(2*i+1)/(2*m) for i in range(m)]
prices=[price(B*(a/2).cos_pi()) for a in theta]
coeff=[(2 if k else 1)*sum(v*(k*a).cos_pi() for v,a in zip(prices,theta))/m
       for k in range(m)]
K=-4*coeff[2]-sum(k*k*(k*k-1)*abs(coeff[k])/3 for k in range(3,m))
E=A(2*m)*d+4*A(10**13)/rho**(2*m)/(1-A(1)/rho**2)+A('1e-60')
intercept=sum((-1)**j*c for j,c in enumerate(coeff))-E
slope=2*sum(coeff[1::2])/B**2
print('Second derivative, upper',(-K).str(14),'total interpolation debit',E.str(12))
print('Intercept lower',intercept.str(39),'slope lower',slope.str(25))
L=A('.16692231009554064768247581')
kappa=A('1.08459e-7')
print('Margins',(intercept-L).str(12),(slope-kappa).str(12))
assert K>0 and slope>A('1.08459405554e-7')>kappa
assert intercept>A('.16692231009554064768247581466418')>L
print('PASS independent corrected thirteen-panel chord')
