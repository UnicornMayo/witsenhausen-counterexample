"""Exact polynomial certificate for the contact force. No project imports."""
from flint import fmpq as F, fmpq_poly as P
from os import environ
from math import comb, factorial
if not __debug__: raise RuntimeError('Enable assertions')
t=P([0,1]); u=t*t; b=1-u; k=F(7,2)
# Lists in x, coefficients in Q[t].
def prod(A,B):
    C=[P([]) for _ in range(len(A)+len(B)-1)]
    for i,f in enumerate(A):
        for j,g in enumerate(B):C[i+j]+=f*g
    return C
def sub(A,B):
    n=max(len(A),len(B))
    return [x-y for x,y in zip(A+[0]*(n-len(A)),B+[0]*(n-len(B)),strict=True)]
def mean(A,mu):
    M=[P([1]),mu]
    for i in range(1,len(A)):M.append(mu*M[-1]+i*M[-2])
    return sum(f*m for f,m in zip(A,M))
def bern(B,l,r):
    # The numerator is even in t, vanishes through order one.
    assert not B[0] and not B[1]
    assert all(B[j]==0 for j in range(1,B.degree()+1,2))
    C=P([B[2*j+2]/2 for j in range(B.degree()//2)])
    D=C(P([l,r-l]))
    n=D.degree()
    assert n==17
    Y=[sum(D[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
    print('t^2 in',l,r,'degree',n,'control floors in 10^-6')
    print([int((y*10**6).floor()) for y in Y])
    assert all(y>F(6,10000) for y in Y)
U=F(68,100)
for v in [F(0),U]:
    assert 1-9*v/8>0
    lower=k-1+v/2-v*(k+v/2-2)**2/(16*(1-9*v/8))
    assert lower*(1-U/8)>2
T=[t/4,F(563,1000),124*t/1000,F(-757,10000),-129*t/10000,
   F(459,100000),372*t/1000000,F(-93,1000000)]
Cp=[-t/2,1]; Cm=[k*t-b*t/2,-b]
Hp=[1-u/2,t]; Hm=[-b]
R=sub(Hp,prod(Cp,T)); S=sub(Hm,prod(Cm,T))
E=mean(prod(sub([-x for x in R],Hp),T),t/2)+mean(prod(sub([-x for x in S],Hm),T),-t/2)
V=mean(prod(R,R),t)+mean(prod(S,S),-t)
W=mean(prod(R,S),0*t)
expu=sum((u/2)**j/factorial(j) for j in range(6))+2*(u/2)**6/factorial(6)
debit=(1-u/4+u*u/32)*(expu*V+2*W)
for l,r,target in [(0,F(35,100),F(527,1000)),(F(35,100),U,F(5795,10000)-F(15,100)*u)]:
    bern(2*u*(2-k*F(17,100)-target)+2*t*E-debit,l,r)
L=F(59,100)
assert L*L<F(35,100) and F(82,100)**2<U
assert F(5795,10000)-F(45,100)*U>0
a=F(1,25)
assert L*F(527,1000)>2*a*(F(44,10)-L)
assert L*F(527,1000)>a*(F(86,10)-L)-F(86,1000)/F(86,10)
assert F(527,1000)*L*L/2>F(86,1000)
for p,r in [(11,100),(13,110),(17,135)]:
    assert F(527,1000)+k*(F(17-p,100))>2*a*(F(1000,r)-1)
print('PASS force, both upper tests, integrated error and three factors')
