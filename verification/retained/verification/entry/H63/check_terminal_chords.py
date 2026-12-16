"""Fixed rational inequalities for H60. No quadrature, solver or varying inputs."""
from fractions import Fraction as F
from math import factorial
import os
if not __debug__: raise RuntimeError('Enable assertions')
def f(x):return F(str(x))
def low(x):return sum(x**i/factorial(i) for i in range(15))
def exp(x):
 assert 0<=x<16
 return low(x)+x**15/factorial(15)/(1-x/16)
def up(x):return str((x*10**7).__ceil__())+'e-7'
def tails(z,p,Q):
 z,p,Q=map(f,(z,p,Q))
 assert f(.399)<p*low(z*z/2)
 assert p*(z*z+2)<Q*z*(z*z+3)
assert 2*f('3.1415')*f('.399')**2>1
def mills_low(z):return z*(z*z+5)/(z**4+6*z*z+3)
def mills_high(z):return (z*z+2)/(z*(z*z+3))
z=f('20.98')/5
def relative(x):
 t=f(x)/5
 return mills_high(t)/mills_low(z)/low((t*t-z*z)/4)**2
r=relative('27.66')
eta=relative('23.26')/(1-r)
print('Gaussian mass bounds',up(r/(1-r)),up(eta))
assert r/(1-r)<f('.00117') and eta<f('.122')
assert 25<f('23.26')*f('1.075') and 25<f('18.65')*f('1.341')
tails(2.50,.0176,.0063)
tails(2.85,.00690,.00221)
rho=f('.00117')
e=f('.607')
assert e*low(f('.5'))>1
def broad(u,v,i,j,c,h):
 u,v,j,c,h=map(f,(u,v,j,c,h));w=u+v
 V=u*u/4+f(.122)*(f(.146)*u+2*f(.146)**2)
 x=u+f(.018) if i else w
 J=f(4.31)*V*exp(V/2+(w*u/2+w*w*V/4 if i else w*w))
 P=5+F(125,8)*w+F(125,24)*(4+2*w*w)+F(625,32)*w
 C=rho*w*(w+e)*exp(w*w/2)+f('.000468')*P*exp((x*x+V)/2+f(2.5)*x)
 C+=f('.0063')*(4+w*w)+f('.0176')*(4*w+f(2.5)*w*w)
 z=f('.08')*(f('4.61')/u if i else f('4.40')/v)
 print('broad',u,v,'J C reciprocal',up(J),up(C),up(z))
 assert J<j and C<c and z<h and j+c+h<f(1.809)
broad(.59,.59,True,.69,.42,.63)
broad(.25,.59,True,.13,.19,1.48)
broad(.25,.59,False,.23,.48,.60)
broad(.25,.24,False,.142,.160,1.47)
assert f('.08')<f('.054')*(f('1.809')-f('.142')-f('.160'))
w=f('.366');V=f('.003');L=f('2.85')
I=(4+2*w*w)*V*exp(V/2+w*w)
T=(4+4/(L*L-1))*f('.00221')+(4*w+w*w*L)*f('.0069')
B=rho*(w+e)*exp(w*w/2)
D=rho*(1+w+e)*exp(((1+w)**2+V)/2)
assert L*w<2
def moment(j,l,h):
 return sum((1+(i==8))*w**i/factorial(i)*(h**(i+j+1)-l**(i+j+1))/(i+j+1) for i in range(9))
def poly(a,l,h):return sum(x*moment(j,F(l),F(h)) for j,x in enumerate(a))
b=2*w+D
A=poly([b*(w+e),4*(w+e)+b,4-b*(w+e),-b],0,1)
A+=poly([2-2*w*w,3*w,4+2*w*w,2*w],1,L)
M=2*w*B+B*B/2+rho*f('.399')*exp((w*w+V)/2)*A
print('narrow I T M total',up(I),up(T),up(M),up(I+T+M))
assert I+T<f('.038') and M<f('.064') and I+T+M<f('.099')
k=f('2.07484')
assert k-f('.099')>f('.08')/f('.0405')
assert f('9.01')*f('.0406')<w and (f('1.341')*f('.0406'))**2<V
p=f('.054')
h=f('.49');U=f('.0053')
assert f('9.01')*p<h and (f('1.341')*p)**2<U
d=(h*h-w*w+U-V)/2+(h-w)*L
assert d<f('.409') and (h/w)**2*exp(2*d)<f('4.1')
assert (4+2*h*h)*U*exp(U/2+h*h)<f('.032')
assert (4+4/(L*L-1))*f('.00221')+(4*h+h*h*L)*f('.0069')<f('.030')
assert k-f('.032')-f('.030')-f('4.1')*f('.064')>f('.08')/p
assert f('.18')*low(f('.746')*f('2.33'))>1
last=k-f('.038')-f('.18')*f('.064')
print('width certificate',up(f('.08')*f('9.01')/last))
assert f('.08')*f('9.01')/last<f('.356')
assert f('.0405')*f('6.68')<f('.356')
x=f('.193')
assert f('.0405')*(f('4.61')+f('.122')*f('1.075'))<x
def inward_moment(j,l,h):
 return sum((1+(i==8))*x**i/factorial(i)*(h**(i+j+1)-l**(i+j+1))/(i+j+1) for i in range(9))
def inner(a,l,h):return sum(y*inward_moment(j,F(l),F(h)) for j,y in enumerate(a))
I=(4+2*w*w)*V*exp(V/2+w*x)
b=2*w+rho*(1+w+e)*exp(((1+x)**2+V)/2)
A=inner([b*(w+e),4*(w+e)+b,4-b*(w+e),-b],0,1)
A+=inner([2-2*w*w,3*w,4+2*w*w,2*w],1,L)
M=2*w*B+B*B/2+rho*f('.399')*exp((x*x+V)/2)*A
print('inward total',up(I+M+T))
assert I+T+M<f('.079') and k-f('.079')>f('.08')/f('.0401')
print('PASS')
