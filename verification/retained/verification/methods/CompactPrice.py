"""Three compact pair corrections by the same two shifted Gaussian halves."""
import os
from math import comb,factorial
from flint import arb as A, arb_poly as P, ctx
from Binary import power_half,tail
assert __debug__
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
ctx.prec=192
one=A(1);unit=A('1e-6')
def row(s):return tuple(A(t) for t in s.split())
def show(label,*xs):print(label,*[x.str(11) for x in xs])
def half(d,z):return power_half(z,d,20)
def moments(d,L,s=0):
    r,l=half(d,d/2+L/d-s),half(d,d/2-L/d-s)
    return [x+(-1 if not s and i%2 else 1)*y for i,(x,y) in enumerate(zip(r,l))]
def average(p,m):
    assert len(p)<=len(m)
    return sum(x*m[i] for i,x in enumerate(p))
def hermite(x,n,sign):
    h=[P([1]),x]
    for k in range(1,n):
        h.append((x*h[-1]+sign*h[-2])*(one/(k+1)))
    return h
def coeffs(interval,n,sgn):
    # Coefficients of h_j(z+sgn*t) in the Bernstein basis for z.
    lo,hi=interval
    h=hermite(P([0,sgn]),n,-1)
    for i in range(n+1):
        c=P([1,lo])**(n-i)*P([1,hi])**i
        b=[c[k]/(comb(n,k)*factorial(k)) for k in range(n+1)]
        yield [sum(b[k]*h[j-k] for k in range(j+1)) for j in range(n+1)]
def hull(x,y):return x.union(y) if x is not None else y
def product(a,b):
    return (a.lower()*b).union(a.upper()*b)
def signed(X,Y,m,U,V,Dmax,t):
    # t is the displacement interval. Bound t(d+t) before forming the
    # Bernstein coefficients. The moment argument alone is shifted.
    F=E=A(0);D0=E0=A('1e9')
    for (x,y,M,s) in [(X,Y,U,1),(Y,X,V,-1)]:
        f,e=[None]*8,[None]*8
        for h in coeffs(x,8,s):
            z,z2=h[1],2*h[2]+1
            for k in coeffs(y,2,-s):
                w,w2=k[1],2*k[2]+1
                D=average(z2*w+z*w2-z-w,m)
                J=average((z2 if s>0 else w2)+z*w,m)+t*average(z+w,m)
                assert D>0 and J>0
                D0,E0=D0.min(D.lower()),E0.min(J.lower())
                for i in range(2,8):
                    G=(i+1)*(w2-1)*h[i+1]-i*w*h[i]-h[i-1]
                    H=s*((i+1)*w*h[i+1]-(i-1)*h[i]+h[i]*(t*(Dmax+t)))
                    f[i]=hull(f[i],average(G,m)/D)
                    e[i]=hull(e[i],average(H,m)/J)
        F+=sum(product(M[i],f[i]) for i in range(2,8))
        E+=sum(product(M[i],e[i]) for i in range(2,8))
    return F,E,D0,E0
def envelope(z,M):
    # Bounds on a tilt and its first two derivatives after factoring exp(H|t|).
    h=hermite(P([z,1]),7,1)
    g=hermite(P([z+M[0],1]),8,1)
    T=[g[8-j]*(z*M[1]).exp()*abs(M[8]).upper() for j in range(3)]
    return T,[T[j]+sum(abs(M[i]).upper()*h[i-j] for i in range(2,8)) for j in range(3)]
def maximum(p,q):return P([p[i].max(q[i]) for i in range(max(len(p),len(q)))])
def correction(box,U,V,shift=A(0)):
    t=A(0).union(shift)
    d,D,L,R=row(box)
    assert d*d>2*R
    X=d/2+L/d,D/2+R/D
    Y=d/2-R/d,D/2-L/D
    assert X[0]>1 and Y[0]>1
    assert L>D*shift
    l,r=moments(d,R),moments(D,L-D*shift)
    m=[(u/l[0]).union(v/r[0]) for u,v in zip(l,r)]
    m[0]=one
    F,E,D0,E0=signed(X,Y,m,U,V,D,t)
    (a,b,c),(u,v,w)=envelope(X[1],U)
    (f,k,q),(j,h,z)=envelope(Y[1],V)
    x,y=P([X[1],1]),P([Y[1],1])
    F1=x*(y*y-1)*a+D*y*b+y*c+y*(x*x-1)*f+D*x*k+x*q
    E1=(x*y+1+shift*(D+shift))*(a+f)+D*(b+k)+c+q
    I=A('1.001');m0=maximum(u,j);dif=m0+A('.0005')
    B=maximum((y*(x+D)-1)*v+y*w,(x*(y+D)-1)*h+x*z)
    F2=I*(D*(x*y-1)*dif*dif*A('.25')+dif*B+2*D*v*h+v*z+w*h)
    S=y*h+z
    E2=I*(I*S*dif+m0*(S+(D+x+shift)*v+w)+D*(x+shift)*maximum(u*u*A('.25'),j*dif))
    t=[x/l[0] for x in moments(d,R,A('.74'))]
    out=[]
    for base,p,q,denom in [(F,F1,F2,D0),(E,E1,E2,E0)]:
        assert all(x>=0 for x in p) and all(x>=0 for x in q)
        err=average(p+q,t)/denom
        full=(base+A(0,1)*err)/unit
        show('linear, error, correction in millionths',base.lower()/unit,base.upper()/unit,err.upper()/unit,full.lower(),full.upper())
        out.append(full)
    return out
def group(s):
    a,b,u,v,c,d,q=row(s)
    assert a>A('-.37') and b<A('.37') and v<1000 and a<0 and b>0
    H=abs(a).max(b)
    return [H,b,u.union(v)*unit,c.union(d)*unit]+[
        A(-1 if i%2 else 0).union(one)*q*unit*H**(i-4) for i in range(4,9)]
def ray(d,D,L,R):
    # The tilted observation has variance at most 1.
    base,rad,P=row('.137 .051 .705')
    assert 1/d<base and A('.37')/d<rad and one/2+R/d**2<P
    assert d**2/2-R-A('.37')*d>14
    assert P*(1-P)-2*base**2>A('.17')
    assert (P**2+base**2).sqrt()+2*rad<A('.84')
    assert 3*rad<A('.16') and base**2<A('.02')
    z=A('.37')*(D/2+R/D)
    boost=A('.0005').exp()*(1+A('.001')*(z.exp()-1-z)/A('.37')**2)
    assert boost<A('1.05')
    force=A('1.05')*A('2.16')*(A('.84')**2+A('.02'))/A('.17')
    assert 3*rad+4*A('.34')/d<A('.36')
    price=2*A('1.05')*A('1.001')*A('1.36')*A('.84')
    assert force<10 and price<10
def test(label,box,U,V,rawbounds,ratio,final):
    print(label)
    ray(*row(box))
    lo,hi,elo,ehi=row(rawbounds)
    F,E=correction(box,U,V)
    assert lo<F<hi and elo<E<ehi
    f0,f1,e0,e1=row(final)
    pad=10*A(ratio)
    assert lo-pad>f0 and hi+pad<f1 and elo-pad>e0 and ehi+pad<e1
    show('with ray, corrections in millionths',lo-pad,hi+pad,elo-pad,ehi+pad)
assert A('.0005').exp()<A('1.001')
assert A('.0313')**3/4<8*unit and A('.0241')**3/4<4*unit
for p,x,s,t in [row('.03866 31.66 94 9'),row('.03865 31.966 94 9'),row('.03854 40.09 45 3.1')]:
    b=25*p/x
    assert 3*b**3<s*unit and 9*b**4<t*unit
assert A('.357')*A('.03854')**2<531*unit
u4=group('-.03 .24 808 850 40 48 8')
v5=group('-.354 .0313 0 817 -94 8 9')
u5=group('-.0313 .34 0 840 -8 94 9')
v6=group('-.367 .0241 0 531 -45 4 3.1')
test('first','7.31 8.83 8.66 9.45',u4,v5,'1100 6800 200 5200','35','-1000 8000 -1000 8000')
test('refined','8.054 8.094 8.990 9.061',u4,v5,'2500 4600 2100 3900','15','2300 4800 1900 4100')
test('sixth','8.07 9.50 11.70 13.20',u5,v6,'-1450 8500 -2100 7100','1.4','-1500 9000 -2200 7200')
# Earlier actions. The same mass lower bound controls the posterior RMS.
for g,M,x,y in [row('7.25 6e-7 24.25 31.66'),row('7.8 6.5e-11 31.979 40.09')]:
    assert tail(x/5)-tail(y/5)>M
    assert A('.001')-2*M.log()<49
    remote=10*(2*g+9)**3*(-g*g).exp()/M
    assert remote<A('1e-11')
    show('earlier actions',g,M,remote)
assert A('7.31')-A('.0313')>A('7.25') and A('8.07')-A('.0241')>A('7.80')
assert 8*A('1.001')<10
assert A('.08')*(A('4.40')+25/A('38.81'))+A('.17')/A('3.75')<A('.45')
assert A('.04')*A('.03854')*A('.61')**2+A('1e-11')<A('.00061')
assert A('.0000082')+A('1e-11')<A('.000009')
print('PASS three compact pairs, the same ray allowance, and earlier actions')

print('displaced inward price at sixth switch')
v5c=group('-.34 .0313 0 840 -94 8 9')
_,displaced=correction('8.070 8.079023 9.0149 9.0360',u4,v5c,A('.34'))
ray(*row('8.070 8.079023 9.0149 9.0360'))
assert 1500<displaced<4900
assert A('8.070')-A('.0313')>A('7.25')
assert A('8.0707')>A('8.070') and A('8.0773')+A('.00002275')<A('8.079023')
assert A('9.0255')-A('.0075')-A('.000035')>A('9.0149') and A('9.0255')+A('.0075')<A('9.0360')
assert A('8.10')-A('.00002275')>A('8.09')
print('PASS displaced row for all actions through .34, including the ray allowance')
