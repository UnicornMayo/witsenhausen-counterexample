"""Exact outward rational arithmetic. No external libraries."""
from fractions import Fraction as F
from math import isqrt
def up(x):
    n=10**14
    q=F(x)*n**2
    y=F(1+isqrt(q.numerator//q.denominator),n)
    assert y*y>x
    return y
def decimal_upper(x):
    n=10**10
    y=-(-x*n//1)
    return f"{y//n}.{y%n:010d}"
a,s,J,Delta=map(F,['.04','5','.167','1.425e-22'])
R=s+up(J/a)
sender=up(2*R/(a*s))*up(Delta)
assert sender<F('1.01e-10')
print('R <',decimal_upper(R), 'sender times 10^10 <',decimal_upper(sender*10**10))
for c,Mlim,Klim,Clim,Tlim in [(1,'1.99','.90','20','2.4e-10')]:
    M=(1+up(c*J))**2
    K=up(8*c*a*M+M**2/s**2)
    C0=1+up(c*J/a)/2+up(2*R*K/a)
    C=up(C0**2+2)
    T=C*up(Delta)
    assert M<F(Mlim) and K<F(Klim) and C<F(Clim) and T<F(Tlim)
    print('Signed comparison')
    for name,v in [('M',M),('K',K),('C0',C0),('sqrt(C0^2+2)',C),('receiver times 10^10',T*10**10)]:
        print(name,'<',decimal_upper(v))
print('PASS response estimates at the article ceiling')
