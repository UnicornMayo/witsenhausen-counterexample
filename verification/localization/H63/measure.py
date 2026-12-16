"""Directed scalar checks of H63 -> L63. No files or replay code used.
Requires python-flint 0.9.0 and assertions. Geometric premises in measure.md.
"""
from flint import arb as A,ctx
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Assertions required")
ctx.prec=280
def nums(s): return tuple(A(a) for a in s.split())
def show(k,*v): print(k,*(x.str(13) for x in v))
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x): return (x/A(2).sqrt()).erfc()/2
def q(x): return Q(x/5)
def Z(x,y):return q(x)-q(y)

for line in ['5.70 7.70 2.38 4.19','6.02 7.35 2.54 4.04','5.10 8.06 2.08 4.36','5.45 8.60 2.28 4.61']:
    dl,dh,l,h=nums(line)
    a=A('.038')*(dl-l)**2-A('.17')-l*l/25
    b=A('.038')*h*h-A('.17')-(dh-h)**2/25
    assert a>0 and b>0
    show('Movement margins '+line,a,b)

L=A('.039675')
for line in ['4.19 4 .100 4.30 4.53 3.90 4.1 .04619','4.19 4.15 .110 4.59 4.75 4.1 4.52 .039573','4.36 4.15 .135 4.67 4.78 4.1 4.52 .039573','4.61 4.4 .135 4.96 4.96 4.1 4.72 .039609']:
    c,R,f,t0,t1,g1,g2,k=map(F,line.split())
    assert t0-min(F('.59'),f*R)>=g1
    assert t1-F('.053')*R>g2
    assert min(F('.59'),c*f)+min(F('.59'),R*f)<(F('.85') if R==4 else F('1.2'))
    assert k*c<F('.201') and k*(c+R)<F('.386')
    assert c+R<({F('4.1'):F('8.4'), F('4.52'):F('8.68'),F('4.72'):F('9.30')}[g2])
assert (1-A('.039573'))*A('5.7')-(A('.132')-A('.039573'))*A('4.19')>A('5.08')
assert A('5.10')-4*A('.04619')>A('4.52')
assert A('5.10')-L*A('4.15')>A('4.92') and A('5.45')-L*A('4.4')>A('5.27')
for line in ['4.04 .161','4.19 .167','4.4 .175']:
    h,r=nums(line)
    assert h*L<r
assert A('4.61')*A('.0424')<A('.196')
assert A('9.01')*A('.039609')<A('.357')
assert A('8.77')*L<A('.348')

# Early.tex match hypothesis. Residual range of log mass and upper bound
# on b-y from integrating a translated normal over [-2.08,R].
for line in ['7.5 15.2 4.15 5.63','15.2 23.3 4.4 8.53']:
    l,h,R,u=nums(line)
    lo=(q(l-A('2.08'))/q(l+A('2.75'))-1).log()
    hi=(q(h-A('4.36'))/q(h+R)-1).log()
    assert lo>A('1.25')+A('.386')**2*((A('3.416')+A('.19')*A('1.25'))**2+1)/8
    assert hi<u
    x=l-25*A('.047')*(A('3.416')+A('.19')*u)
    shift=A('.047')*(5*(phi(x/5)-phi((x+R)/5))-x*Z(x,x+R))/Z(x-A('2.08'),x+R)
    show('Early log range and shift',lo,hi,shift)
    assert shift<A('.055')
assert A('.0014')*(1-A('-.9').exp())<A('.00085')

# Terminal-chords: exact integration for the one-sided debit polynomials.
r=A('.00117')
assert q(A('27.66'))/Z(A('20.98'),A('27.66'))<r
assert q(A('23.26'))/Z(A('20.98'),A('27.66'))<A('.122')
assert 25/A('23.26')<A('1.075') and 25/A('18.65')<A('1.341')
assert A('.135')*A('1.075')<A('.146') and A('.122')*A('.146')<A('.018')
def poly(x,l,h,a):
    v=((x*h).exp()-(x*l).exp())/x
    total=a[0]*v
    for k,c in enumerate(a[1:],1):
        v=(h**k*(x*h).exp()-l**k*(x*l).exp()-k*v)/x
        total+=v*c
    return total
def debit(w,x,V,delta):
    t=delta
    h=A('2.50')+A('.35')*t
    a=A('.607')
    B=r*(w+a)*(w*w/2).exp()
    D=r*(1+w+a)*(((1+x)**2+V)/2).exp()
    b=2*w+D
    T=(4+4*t/(h*h-t)+(1-t)*w*w)*Q(h)+(4*w+w*w*h)*phi(h)
    M=w*B+t*(B*B+2*w*B)/2
    M+=r*phi(A(0))*((x*x+V)/2).exp()*(
        poly(x,A(t),h,[2-2*t*w*w,(5-2*t)*w,4+2*w*w,2*w])
        +t*poly(x,A(0),A(1),[b*(w+a),4*(w+a)+b,4-b*(w+a),-b]))
    return T,M
for inward,u,v in [(True,'.59','.59'),(True,'.25','.59'),(False,'.25','.59'),(False,'.25','.24')]:
    u,v=A(u),A(v)
    V=u*u/4+A('.122')*(A('.146')*u+2*A('.146')**2)
    w=u+v
    x=u+A('.018') if inward else w
    J=A('4.31')*V*(V/2+(w*u/2+w*w*V/4 if inward else w*w)).exp()
    T,M=debit(w,x,V,0)
    G=A('1.809')-J-T-M
    margin=G-A('.08')*(A('4.61')/u if inward else A('4.4')/v)
    show('Censored displacement margin',margin)
    assert margin>0
assert A('.08')/G<A('.054')
for p in nums('.0406 .054'):
    w=A('9.01')*p
    V=(A('1.341')*p)**2
    I=(4+2*w*w)*V*(V/2+w*w).exp()
    T,M=debit(w,w,V,1)
    margin=A('2.07484')-I-T-M-A('.08')/p
    show('Censored slope margin',margin)
    assert margin>0 and w<A('.55')
    if p<A('.05'):
        assert A('.08')/(A('2.07484')-I-T-M)<A('.0405')
        assert I+T<A('.038') and M<A('.064')
for d in nums('0 2.33'):
    W=A('.08')*(A('6.68')+d)/(A('2.07484')-A('.038')-A('.064')*(-A('.746')*d).exp())
    show('Censored width upper',W)
    assert W<A('.356')

# Ordered mean and cut boxes via exact fractions. Spacing lower uses the
# stronger physical support bound when the radii alone are insufficient.
targets=['-.96 7.54 5.69 7.68 2.37 4.21 2.37 4.21 2.68 11.02',
         '5.20 15 4.92 8.42 2.21 4.36 1.90 4.54 7.32 19.09',
         '10.25 19.35 4.92 8.42 2.58 4.32 1.90 4.54 12.42 23.44',
         '15.35 27.66 5.27 8.98 2.57 4.58 2.08 4.81 17.85 32.06']
def edge(i,line):
    # inner and outer fixed points, source distances, spacing, action radii
    y,Y,z,Z,a,b,c,d,p,P,r,s=map(F,line.split())
    vals=[y+a,Y+b,max(F('5.27' if i==3 else '4.92'),p-r-s),P+r+s,a-r,b+r,c-s,d+s,z-s,Z+s]
    box=list(map(F,targets[i].split()))
    assert all(x>=l if j%2==0 else x<=l for j,(x,l) in enumerate(zip(vals,box))), (i,vals)
edge(0,'-3.50 3.50 2.85 10.85 2.54 4.04 2.54 4.04 6.02 7.35 .161 .167')
edge(1,'2.85 7.50 7.50 15.20 2.38 4.19 2.38 4.19 5.70 7.70 .167 .167')
edge(1,'7.50 10.85 12.60 18.91 2.75 4.15 2.08 4.36 5.10 8.06 .167 .175')
edge(2,'7.50 15.20 12.60 23.26 2.75 4.15 2.08 4.36 5.10 8.06 .167 .175')
edge(3,'12.60 23.26 18.05 31.86 2.75 4.40 2.28 4.61 5.45 8.60 .175 .196')
for i,line in enumerate(['-.554 2.202','.765 4.384','1.747 5.765','2.70 8.518']):
    t,u=nums(targets[i])[:2]
    l,h=nums('4.75 8.77')
    L2,H2=(l,h) if i!=3 else nums('5.12 9.02')
    v=(Z(t-l,t)/Z(t,t+H2)).log()
    w=(Z(u-h,u)/Z(u,u+L2)).log()
    a,b=nums(line)
    assert a<v and w<b
    show('Log mass '+str(i),v,w)
M=Z(A('19.35'),A('24.10'))
N=Z(A('27.66'),A('32.78'))
assert M>A('.00005') and N>A('8e-9')
R=q(A('20.90'))/Z(A('15.78'),A('20.90'))
assert R<A('.020')
show('Nonterminal, terminal mass minima, tail ratio',M,N,R)
assert A('4.4')*(1-A('.0406'))>A('4.209')
assert A('4.4')+25/A('20.90')<A('5.60')
assert (A('2.85')**2+A('4.25')).sqrt()-A('2.85')<A('.75')

# Lower slope from the curvature tail integral.
d,e,C,B=nums('2.85 3.05 2.70 .635')
E=A('.17')+L*A('4.4')**2/25
assert 2*E<B**2 and A('.17')+A('.0433')*A('4.61')**2/25<A('.21')
assert ((d+A('.348'))**2-2*M.log()).sqrt()<d+C
assert (e*e-d*d)*(2*e+C+B)<4*e
def tail(t,j):
    if j==0:return Q(t)
    if j==1:return phi(t)
    return t**(j-1)*phi(t)+(j-1)*tail(t,j-2)
def tail2(t,k):return 2*(tail(t,k+2)-t*t*tail(t,k))
H=2+(d*d-1)*E+B**2*tail2(d,0)+C*C*tail2(e,0)+4*C*tail2(e,1)+4*tail2(e,2)
show('Curvature upper, slope lower',H,A('.08')/(H+A('.08')))
assert H<A('3.850') and A('.08')/(H+A('.08'))>A('.0203')

# Source and action moments. Use twelve subintervals of the initial
# start instead of three. Centered Gaussian recurrence around the mean.
def moments(t,h):
    p=Z(t,t+h)
    b=phi(t/5)/(5*p)
    c=phi((t+h)/5)/(5*p)
    u=25*(b-c)
    moments=[A(1),A(0)]
    for j in range(1,4):
        moments.append(25*(j*moments[j-1]+b*(t-u)**j-c*(t+h-u)**j)-u*moments[j])
    return moments[2],moments[4]
for i,line in enumerate(['-4.385 .96 .00910 .000900 .000164','-.96 7.54 .00859 .000887 .000162',
                         '5.20 15 .00606 .000729 .000125','9.53 19.35 .00428 .000530 .000084',
                         '15.35 27.66 .003008 .000380 .000057']):
    t,u,v,b,f=nums(line)
    W,D=nums('8.77 .039675' if i<4 else '9.02 .0424')
    step=(u-t)/12
    grid=[moments(t+k*step,W) for k in range(13)]
    y=grid[0][0]
    V=D**2*y
    fourth=D**4*max(m[1].upper() for m in grid)/(1-step**2*y/1000)
    z=V.min((fourth/3).sqrt())
    third=(z*(fourth-z*z)).sqrt()
    show('Moment caps '+str(i),V,third,fourth)
    assert 0<V<v and 0<third<b and 0<fourth<f
    if i<4: assert V**2*(V+A('.364')**2).exp()<A('.000122')
print('PASS conditional geometric bounds and source moments')

# Independent signed logistic cuts (I62 section 6), with midpoint
# remainder 2500*length*step^2/24 on smooth subintervals.
B=A('1.72')
def Y(K,z):
    return K/(1+(K*(B-z)).exp())
p=A('1.82')
k=A('3.9')
assert Y(k,p)>2/p+A('1.20') and Y(k,p)>2*p/(p*p-1)+A('.55')
m=Y(k,p)+sum((Y(k,p+A(i)/5)-Y(k,p+A(i-1)/5))*Q(p+A(i)/5)/Q(p) for i in range(1,7))
a=A('1.2')+(A('.27')/Q(A(1))).sqrt()
assert 2*phi(A(0))*a*(-k).exp()/(k-a)<A('.035')
assert Q(p)*(m-A('.035'))**2/(1+2*Q(p))>A('.27')
assert (A('.27')/(1-Q(A(1)))).sqrt()+phi(A(0))*(k*(1-B)).exp()/(1-Q(A(1)))<A('.60')
def P(k,d,t,z):
    return (k-2*d)*(z*z-t)-z*(z*z+2-t)
def cut(k,W,d,t):
    c=A('2.70') if t else A('1.75')
    total=-t*phi(A(0))*Y(k,A(0))
    for i,j,a0 in ([(0,100,-W),(100,270,d)] if t else [(0,175,d)]):
        step=A(1)/2000
        s=A(0)
        for q0 in range(20*i,20*j):
            z=step*(2*q0+1)/2
            s+=Y(k,z)*phi(z)*P(k,a0,t,z)
        total+=step*s
    return total-2500*c*step**2/24
def neg(k,W,t):
    v=k*(-k*B).exp()
    return W*v*(-2*k/W).exp()+t*phi(A(0))*v*(v/2+2*W)/k
for K,cost in [('3.90','.15'),('4.10','.007'),('5.27','.001')]:
    k,cost=A(K),A(cost)
    W=A('1.20')
    terms=[]
    for d in nums('0 .20 .60'):
        a1=k-2*d
        if a1*a1<8:
            z=A('1.75')
            f=cut(k,W,d,0)+k*(a1*Q(z)+(a1*z-z*z-4)*phi(z))
        else:
            if d>A('.19'):
                assert P(k,d,0,A('1.75'))>0 and cut(k,W,d,0)>0
            h=(a1+(a1*a1-8).sqrt())/2
            f=k*(a1*Q(h)-2*phi(h))
        terms.append((d,f-neg(k,W,0)))
    lows=[]
    for (x,u),(y,v) in zip(terms,terms[1:]):
        slope=(v-u)/(y-x)
        lows.append(u-slope*x-slope**2/A('3.16'))
    low=min(z.lower() for z in lows)
    assert low<0 and terms[0][1]<0 and low+terms[0][1]>-cost
    show('Broad loss '+K,-low-terms[0][1])
for line in ['4.52 .45 3.983 2.801 .028','4.52 .35 3.983 3.099 .0123',
             '4.72 .40 4.217 3.236 .0085','4.72 .37 4.217 3.316 .0066',
             '5.27 .55 4.838 3.559 .0033']:
    k,W,h,j,cost=nums(line)
    minimum=cut(k,W,W,1)
    assert minimum>0 and P(k,W,1,A('2.7'))>0
    upper=2*neg(k,W,1)
    for d,z in [(A(0),h),(W,j)]:
        assert z>A('2.70') and P(k,d,1,z)>0
        upper+=k*(z*z-3)*phi(z)/(z*z-1)
    assert upper<cost
    show('Narrow cut and loss '+line,minimum,upper)
for i,line in enumerate(['.85 8.40 .053','1.20 9.30 .053','1.20 8.40 .04619','1.20 8.68 .039573','1.20 9.30 .039609']):
    w,H,L=nums(line)
    c=A('.15') if i==0 else A('.007')
    T=A('.08')*H
    for t in [w,A('.5')]:
        assert t*(A('1.81')-c-t**2+t**4/8)>T
    t0=L*H
    piece=[(t0,A('.27')+c)]
    if i==3: piece=[(t0,A('.0123')),(A('.35'),A('.028')),(A('.45'),A('.277'))]
    if i==4: piece=[(t0,A('.0066')),(A('.37'),A('.0085')),(A('.40'),A('.028')),(A('.45'),A('.277'))]
    for t,cost in piece:
        v=t*t*(7*t*t/8).exp()/12
        assert t*(A('2.08')-cost-(4+2*t*t)*v+8*v*v)>T+A('.0002')
print('PASS signed cuts and slope implications')
