"""From K72 to simultaneous measurement inputs. No prices or moments are read."""
import os
if not __debug__: raise RuntimeError('Enable assertions')
from flint import arb as A,ctx
ctx.prec=174
def q(x):return (A(x)/A(2).sqrt()).erfc()/2
def Q(x):return q(A(x)/5)
def f(x):return (-A(x)**2/2).exp()/(2*A.pi()).sqrt()
def show(*args):print(*(x.str(11) if isinstance(x,A) else x for x in args))
L=A(".039675")
for h,r in [("4.04",".161"),("4.19",".167"),("4.40",".175")]:
    assert A(h)*L<A(r)
assert A("4.61")*A(".04240")<A(".196")
assert A("4.4")*L<A(".175")
assert A("5.10")-A("4.0")*A(".039573")>A("4.92")
assert A("5.45")-A("4.40")*L>A("5.27")
assert A("2.38")*2>A("4.75")
assert A("4.36")+A("4.40")<A("8.77")
assert A("2.28")+A("2.85")>A("5.12")
assert A("4.61")+A("4.40")<A("9.02")
assert A("6.02")-A(".161")-A(".167")>A("5.69")
assert A("7.35")+A(".161")+A(".167")<A("7.68")
assert A("8.06")+2*A(".175")<A("8.42")
assert A("8.60")+A(".175")+A(".196")<A("8.98")
for i,row in enumerate(["-.96 7.54 -.554 2.202","5.20 15.00 .765 4.384","10.25 19.35 1.747 5.765","15.35 27.66 2.70 8.518"]):
    x,y,l,h=map(A,row.split())
    a=A("4.75")
    b=A("8.77")
    c,d=(A("5.12"),A("9.02")) if i==3 else (a,b)
    lo=((Q(x-a)-Q(x))/(Q(x)-Q(x+d))).log()
    hi=((Q(y-b)-Q(y))/(Q(y)-Q(y+c))).log()
    assert lo>l and hi<h
    show("log ratio",i,lo,hi)
# Nonterminal branch, full Gaussian posterior
M=A(".00005");w=A(".348")
assert Q("19.35")-Q("24.10")>M
assert A("8.77")*L<w
e=A(".17")+A(".04")*L*A("4.40")**2
g=A(".635")
assert 2*e<g*g
d=A("2.85");r=A("3.05");c=A("2.70")
assert ((d+w)**2-2*M.log()).sqrt()<c+d
assert (r*r-d*d)*(2*r+c+g)<4*r and 2*(r*r-d*d)<4
def mom(t):
    v=[q(t),f(t)]
    for j in (2,3,4):v.append((j-1)*v[j-2]+t**(j-1)*v[1])
    return v
m=mom(d);v=mom(r)
tail=2*g*g*(m[2]-d*d*m[0])+2*sum(u*(v[j+2]-r*r*v[j]) for j,u in enumerate([c*c,4*c,A(4)]))
C=2+(d*d-1)*e+tail
s=A(".08")/(A(".08")+C)
show("mass, error, tail, curvature upper, slope lower",Q("19.35")-Q("24.10"),e,tail,C,s)
assert s>A(".0203")



def R(x):return A(str(x)) if not isinstance(x,A) else x
from math import factorial
h=R('.364')
assert R('1.48')+R('.161')<R('1.65') and R('.15')-R('.161')>R('-.012')
assert R('3.50')+R('.161')<R('3.67')
assert R('.04060')<R('.04240')<R('.04330')
assert R('.363501')<h and R('.357')<h
assert R('4.96')-R('.196')>R('4.60')
assert R('4.4')*(1-R('.04060'))>R('4.209')
assert R('2.85')-R('.196')>R('2.65') and R('4.40')+R('.196')<R('4.61')
assert 1805+285==2090 and 3186+440==3626
assert R('.17')+R('.04')*R('.04330')*R('4.61')**2<R('.21')
assert 2*d*(2*d+c+g)>4
# Taylor and point price bounds.
p=R('8e-9')
assert Q('27.66')-Q('32.78')>p and -2*p.log()+R('.01')<38
W=R('7.1')
assert A(38).sqrt()+h<W
z=A(3).sqrt().sqrt()
U=A(factorial(10)).sqrt()*(W+2*z)**2+20*A(factorial(9)).sqrt()*(W+2)
E2=R('.08')+2+A(2).sqrt()*(z+A(3+76+38**2).sqrt().sqrt())**2+4*R('.27').sqrt()
assert U<factorial(9) and E2<100 and R('.219')<h
show('Taylor tenth derivative, remainder modulus, slope denominator',U,U/factorial(9),E2)
v=R('4.18');u=R('3.156')
mills=(1+u*u)/(v*u)*((u*u-v*v)/2).exp()
assert mills*51<1
z=Q('27.66')
free=z/(Q('20.98')-z)
assert free<R('.00117')
assert R('4.40')+25/R('20.90')<R('5.60')
assert (R('2.85')**2+R('4.25')).sqrt()-R('2.85')<R('.75')
low=-R('.08')*(R('.00117')*R('5.60')).max(R('.020')*R('.64'))
up=R('.08')*R('.020')*R('6.35')
assert low>R('-.002') and up<R('.01027')
show('ray masses, signed source force',free,mills/(1-mills),low,up)
assert R('.21')+R('.04')*R('.04330')*R('9.02')**2<R('.08')*R('.92')*R('4.92')
assert R('.21')+R('.00008')<R('.211')
assert R('.08')*R('4.81')+R('.0144')+R('.00018')+5*(-R('.765')).exp()<5
assert R('4.91')/2-R('.92')+R('2.21')>0
assert A(2027025*24).sqrt()<factorial(8)
assert R('1.006')**2*R('1.028')**2<R('1.08')
x=R('5.706')
assert 2*x+1>12 and R('8.518')+A(11)/3<x*x
# Complete harmonic denominators on the larger fine domain, including reflected pairs.
L=R('8.71');u=A(1)/6
assert R('.25')-u*u-(L*L+A.pi()**2)*u**4>R('.135')
assert R('.5')-L*u*u>R('.258')
print('PASS launch constants')
