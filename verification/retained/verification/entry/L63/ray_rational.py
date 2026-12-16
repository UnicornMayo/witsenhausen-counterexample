"""Independent rational scalar checks for the physical continuation.

No flint, files or imported verifiers.
"""
from fractions import Fraction as F
from math import factorial, isqrt
from os import environ
if not __debug__: raise RuntimeError('Enable assertions')

scale = 10**24
def upper(x): return F(-((-x*scale)//1), scale)
def rootlo(x): return F(isqrt((x*scale**2)//1), scale)
def root(x): return rootlo(x) + F(1, scale)
def expu(x):
    # exp(|x|/128) bracket by Taylor and a geometric tail.
    t = F(abs(x),128)
    assert t <= 1
    p = sum(t**j/factorial(j) for j in range(25))
    p = upper(p+2*t**25/factorial(25) if x >= 0 else 1/p)
    for _ in range(7):
        p = upper(p*p)
    return p
def atan(z):
    p = sum((-1)**j*z**(2*j+1)/(2*j+1) for j in range(20))
    return p, p+z**41/41
x,y = atan(F(1,5))
a,b = atan(F(1,239))
pl,pu = F('3.14159265358979323846'),F('3.14159265358979323847')
assert pl < 16*x-4*b < 16*y-4*a < pu
def emit(name,values):
    print(name,'strict upper numerators / 10^12',*[int(v*10**12//1)+1 for v in values])

# Polynomials as ascending coefficient tuples. All coefficients are upper
# bounds obtained from positive expressions. Verify a sufficient derivative
# sign directly, without the exponential-series maximizer.
def plus(*ps):
    return tuple(sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps))))
def times(p,q):
    return tuple(sum(p[j]*q[i-j] for j in range(len(p)) if 0<=i-j<len(q))
                 for i in range(len(p)+len(q)-1))
def mul(c,p):return tuple(c*z for z in p)
def atzero(p,k):
    assert min(p)>=0 and k>0
    # (e^(-ky)p)' <= 0 termwise for the rational majorants used here.
    assert all((j+1)*p[j+1] <= k*p[j] for j in range(len(p)-1))
    return p[0]

h,V,s = map(F,('.364','.005','4.60'))
B = expu(V/2)
def mgf(x): return 1+V/h**2*(expu(h*x)-1-h*x)
def pair(l,u,E,sep,targets):
    l,u,E = map(F,(l,u,E))
    r,t,c = 1/l,h/l,F(1,2)-E/l**2
    J = F(1,4)-1/l**2-(E**2+pu**2)/l**4
    assert l>s+h and l**2>2*E and l*c>h and J>0 and 1/l+u/4<s
    unit = (1,)
    def linear(q):return (q,1)
    def dot(a,b):return plus(times(a,b),(r*r,))
    if sep:
        # Use the stronger decay (l-h)l from the shifted Gaussian.
        K = (l-h)*l
        T = B*mgf(s)*l/rootlo(pl/2)*expu(-s*l+E+pu**2/(2*l*l)+(l/2-E/l)**2/2)
        v = linear(s/l)
        X = linear(root((s+h)**2+1)/l+t)
        Y = linear(root((1-(s-h)/u)**2+r*r)+t)
        Z = (root((1+t)**2+r*r),)
        D = plus(times(plus((1+t,),v),dot(X,Z)),mul(1+2*t,dot(X,Y)))
        L = plus(times(plus(unit,v),Z),mul(1+t,Y),mul(t,X))
        R = plus(mul(1+t,X),mul(2*t,Y),times(v,Z))
    else:
        K = c*l*l-h*l
        T = B*mgf(u/2+E/u)
        def norm(z):return root((z+t)**2+r*r)
        S = norm(c)+norm(1-c)+t
        X = linear(S/2)
        Y = linear((S+t)/2)
        D = plus(times(linear(1+t),dot(X,X)),mul(1+2*t,dot(Y,Y)))
        L = plus(times(linear(1),linear(norm(c))),mul(1+t,linear(norm(c)+t)),
                 mul(t,linear(norm(1-c)+t)))
        R = plus(mul(1+3*t,linear(norm(F(1,2))+t)),times(linear(0),linear(norm(F(1,2)))))
    result = [T*atzero(D,K)/J, T*B*atzero(L,K)/c, 2*T*B*atzero(R,K)]
    emit('pair '+str(l)+' '+str(sep),result)
    assert all(0<v<F(q) for v,q in zip(result,targets))
pair('5.27',9,'8.7',False,('11.88','5.01','1.89'))
pair('6.6','8.2',8,False,('5.315','3.335','1.673'))
pair('5.27',9,'8.7',True,('4.70e-5','2.40e-5','6.90e-6'))
pair('6.6','8.2',8,True,('1.26e-7','8.69e-8','3.76e-8'))

def own(r,L,theta,s,V=F('.003008'),h=h):
    # L <= -log(r). Sine uses x-x^3/6, no evaluation of fractional powers.
    assert r*expu(L)<1
    k = theta*(1-theta)
    assert 0<k and 0<pu*theta<1
    v0 = max(s,(rootlo(h*h+4/k)-h)/2)
    v1 = max(s,(root(h*h+4/k)-h)/2)
    M = (v1+h)*expu((1-theta)*(V/2-L)-k*v0**2/2)
    M /= rootlo(2*pl)*(1-(pu*theta)**2/6)
    return (V*expu((V+h*h)/2)+root(M))**2
for z, tests in [
    (F(0),[(6670,'5.0',90,14630),(1000,'6.9',67,2790),(600,'7.4',62,1830),
           (300,'8.1',57,1046),(100,'9.2',50,465),(30,'10.4',45,217)]),
    (s,[(28000,'3.5',280,24590),(3500,'5.6',200,5640),(1000,'6.9',150,2260),
        (300,'8.1',103,942),(100,'9.2',60,444),(30,'10.4',45,214)])]:
    values = []
    for ratio,L,theta,limit in tests:
        v = own(F(ratio,10**6),F(L),F(theta,1000),z)
        assert v*10**6<limit
        values.append(v)
    emit('own '+str(z),values)
vc = own(F('.00017'),F('8.67'),F('.1'),F(0),F('.0009'),F('.24'))
assert vc < F('.00042')
emit('own central',[vc])

# I_j = integral_{0}^infty t^j exp(-zt-t^2/2)dt, I_0=Q(z)/phi(z).
# Positivity at 8,9 brackets I_0 using exact rational coefficients.
def mills(z):
    a,b = (1,0),(-z,1)
    for j in range(2,10):
        a,b = b,tuple((j-1)*u-z*v for u,v in zip(a,b))
    assert a[0]>0>b[0]
    return -a[1]/a[0],-b[1]/b[0]
def ratio(x,y):
    u,v=F(x)/5,F(y)/5
    p=expu((u*u-v*v)/2)*mills(v)[1]/mills(u)[0]
    assert 0<p<1
    return p/(1-p)
for x,y,limit in [('15.78','20.90','.020'),('20.98','27.66','.00117'),
                  ('15.77','22.45','.00445'),('15.35','20.47','.028')]:
    val=ratio(x,y)
    emit('remaining '+x+' '+y,[val])
    assert val<F(limit)
def mass(x,y):
    t=F(x)/5
    return mills(t)[0]/(root(2*pu)*expu(t*t/2)*(1+ratio(x,y)))
assert mass('19.35','24.10')>F('.00005') and mass('27.66','32.78')>F('8e-9')
assert F('4.4')+F(25)/F('20.9')<F('5.6')
assert root(F('2.85')**2+F('4.25'))-F('2.85')<F('.75')
assert F('.08')*max(F('.00117')*F('5.6'),F('.020')*F('.64'))<=F('.001024')
assert F('.08')*F('.020')*F('6.35')<=F('.01016')

# Triple charges. The site uses its own counts and factor one fifth.
assert expu(F('.005'))<F('1.006')
assert F('1.006')**2*F('1.028')**2<F('1.08')
for d,cap in [('4.92','.00006689'),('5.706','.00000001909')]:
    g=F(d)
    assert (2*g+1)**2>10*(2*g+h) and g*g>F('8.518')+F(11,3)
    def fee(n,l):return F('1.08')*(n*g+1)**3*expu(F(l)-(n-1)*g*g)
    a,b=fee(2,'5.765'),fee(3,'25.554')
    force=4*a+26*b
    site=(6*a+22*b)/5
    emit('remote '+d,[force,site])
    assert 0<site<force<F(cap)
assert (2+F(9,144))*expu(F(36,144))<F('2.7')
assert F('2.7')*2*expu(F(121,288))<F('8.4')
assert expu(F('-.5'))<F('.607')
assert expu(F('-18.995'))<F('8e-9') and 76*F('1.27')+3<100
assert 100*F(7,720)/(1-8*h**2/49)<F('.998')**2
print('PASS rational continuation checks')
