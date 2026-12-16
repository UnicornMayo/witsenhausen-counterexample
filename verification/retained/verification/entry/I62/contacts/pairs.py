"""Affine lower comparisons for the binary Gaussian price, no project imports."""
from flint import arb as A,ctx
from fractions import Fraction as F
from os import environ
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=224
def f(x):
    r=F(str(x));return A(r.numerator)/r.denominator
def survival(x):return (x/A(2).sqrt()).erfc()/2
def density(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
T=[1,-32,160,-256,128]
C=577**2
P=[]
for k in range(9):
    P.append(C*(k==0)-sum(w*v for i,w in enumerate(T) for j,v in enumerate(T) if i+j==k)
             -(P[-1] if k else 0))
assert P.pop()==0
print("degree-seven coefficients",P)
def B(j,x,want=False):
    d=f(x)
    b=A(j).log()/d
    total=second=0
    for side,weight in [(1,j),(-1,1)]:
        h=d/2+side*b
        for i,coef in enumerate(P):
            y=h+i*d
            m=(i*d*(h+i*d/2)).exp()*survival(y)
            total+=coef*weight*m
            if want:
                n=density(h)-y*m
                q=m-y*n
                second+=coef*weight*(b*b*m+2*side*b*n+q)
    assert total>0
    if want:return d*d*total/C,d*d*second*C/((C-1)*total)
    return d*d*total/C
def check(tag,values):
    low=min(int((v*10**9).lower().floor().unique_fmpz()) for v in values)
    print(tag,'min x10^9',low)
    assert low>0
check('components',[B(1,1.50)-f(.696),B(1,3.60)-f(.696)])
R=lambda d:f(.68)+f(.04)*d*(f(8.80)-d)
check('two tested endpoints',[B(3,x)-R(f(x)) for x in [1.52,3.16]])
assert 2/f(3.16)**2>f(.08)/R(f(1.52))+(f(.04)*(f(8.8)-2*f(1.52))/R(f(1.52)))**2
sites=[3.16,3.50,3.8,4.1,4.25,4.4,4.5,4.6,4.7,4.8,4.9,5,5.2,5.4,5.7,6]
values=[B(1,x) for x in sites]
for h,p,k in [(3.85,.56,.34),(4.60,.341,.30),(5,.224,.225)]:
    errs=[]
    for a,b,u,v in zip(sites[:-1],sites[1:],values[:-1],values[1:],strict=True):
        mid=(u*v).sqrt()
        log=(v/u).log()/2
        for z,t in [(a,-1),(b,1)]:
            errs.append(mid*(1+t*log)-f(p)+f(k)*(f(z)-f(h)))
    assert f(p)<f(k)*(f(sites[-1])-f(h))
    check('affine '+str(h),errs)
for p,H in [(.17,2.20),(.13,2.38)]:
    gap=f(.224)+5*f(.225)-2*f(p)-(f(.225)+f(.08)*f(H))**2/f(.16)
    check('protected '+str(H),[gap])
# Optional transfer to the older Jensen tests at 4.03.
B2,M=B(2,4.03,True)
print('B2 lower and c upper',B2.str(15),M.str(15))
assert B2>f(.7527) and M<f(5.327)
print('PASS')
