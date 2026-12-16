"""Independent compact Gaussian multipliers.  No input files."""
import os
from math import comb, factorial, prod
from flint import arb as A, arb_poly as Poly, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec = 388
def R(x): return x if isinstance(x,A) else A(str(x))
def span(a,b): return R(a).union(R(b))
def miderr(x): return A(0,R(x).upper())
def top(x): return x.upper()
def low(x): return x.lower()
def fmt(*args): return '   '.join(x.str(10) for x in args)
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
def Q(x): return (x/A(2).sqrt()).erfc()/2
h=R('.364')
eta=R('.005')
C=eta.exp()
half=A(1)/2
def split(left,right,count):
    return [R(left)+(R(right)-R(left))*j/count for j in range(count+1)]

# Raw source moments via integration by parts, then center by binomial shift.
def normal(x,H):
    a=x/5
    b=(x+H)/5
    p,q=phi(a),phi(b)
    moments=[Q(a)-Q(b),p-q]
    for j in range(2,5):
        moments.append((j-1)*moments[j-2]+a**(j-1)*p-b**(j-1)*q)
    t=-moments[1]/moments[0]
    return tuple(5**n*sum(comb(n,j)*prod([t]*(n-j))*moments[j] for j in range(n+1))/moments[0] for n in (2,4))

def source():
    caps=[(.00910,.000900,.000164),(.00859,.000887,.000162),(.00606,.000729,.000125),(.004024,.000496,.0000772),(.003008,.000380,.000057),(.00428,.00053,.000084)]
    caps=[tuple(map(R,row)) for row in caps]
    for i,(a,b) in enumerate([(-4.385,.96),(-.96,7.54),(5.20,15),(10.25,19.35),(15.35,27.66),(9.53,19.35)]):
        H,L=map(R,(9.02,.0424) if i==4 else (8.77,.039675))
        knots=split(a,b,3)
        mom=[normal(x,H) for x in knots]
        v=mom[0][0]
        scale=1-v*(knots[1]-knots[0])**2/1000
        assert 0<scale<1,(i,scale,v,mom)
        fourth=max(top(t[1]) for t in mom)*L**4/scale
        var=v*L**2
        z=var.min((fourth/3).sqrt())
        third=(z*(fourth-z*z)).sqrt()
        print('source',i,fmt(var,third,fourth))
        assert all(0<x<y for x,y in zip((var,third,fourth),caps[i]))
        if i>=3: assert var<eta
        if i!=4: assert var**2*(var+h*h).exp()<R('.000122')
    for i,j in [(3,5),(5,2)]:assert all(x<y for x,y in zip(caps[i],caps[j]))
    return caps

from integral import raw, use_power_bounds
use_power_bounds()
ctx.prec=192
def moments(a,b,c,d,K):
    return raw(span(a,b),span(c,d),K)

X=Poly([half,1])
Y=Poly([half,-1])
xi=Poly([0,1])
one=Poly([1])
def side(x,z,d,u,v,moms,K):
    def avg(p):
        assert p.degree() < len(moms)
        return sum(p[j]*moms[j] for j in range(p.degree()+1))
    def rms(p):
        y=top(avg(p*p))
        assert 0<=y and y.is_finite()
        return top(y.sqrt())
    H=[one,X]
    T=L=A(0)
    bounds=[A(0)]*9
    for j in range(2,K+1):
        H.append(X*H[-1]-(j-1)*v*H[-2])
        a=H[j]
        b=H[j-1]*j*v
        c=H[j-2]*j*(j-1)*v*v
        Tj=avg(X*(Y*Y-v)*a-Y*b+Y*c)
        Lj=avg(-(X*Y+v)*a+b-c)
        cap=top(d)**j*(x[j-2] if j<4 else x[2]*h**(j-4))/factorial(j)
        m=span(0,cap) if j%2==0 else miderr(cap)
        T+=m*Tj
        L+=m*Lj
        fields=[a,xi*a,b,c,X*b-c,(1+X)*b-c,(v-Y*(1+X))*b+Y*c,X*a,Y*a]
        bounds=[w+cap*rms(g) for w,g in zip(bounds,fields)]
    s=z/low(d)+2
    assert s**4+6*s**2+3<low(d)**4 and low(d)**2>2*z
    mbar=(top(d)/2+z/top(d)).min(top(d)*(half+top(moms[1])))
    assert mbar>1
    err=x[2]*h**(K-3)/(1-h)*(mbar+half).exp()*(A.pi()/(8*mbar)).sqrt()
    T+=miderr(err*(rms(X*(Y*Y-v))+rms(Y)*(top(u)+top(v))))
    L+=miderr(err*(rms(X*Y+v)+top(u)+top(v)))
    tail=[1,1,top(u),top(v),R(1.5)*top(u)+top(v),R(2.5)*top(u)+top(v),3*top(u)+R(1.5)*top(v),R(1.5),R(1.5)]
    return T,L,[top(w+err*t) for w,t in zip(bounds,tail)]

def rectangle(a,b,c,d,m,n,K=7):
    p=moments(a,b,c,d,6)
    assert a*a>max(top(abs(c)),top(abs(d)))+2*K+1
    p+=[miderr(top(p[6])),span(0,top(p[6]))]*(K-2)
    D=span(a,b)
    u,v=span(1/b,1/a),span(1/b**2,1/a**2)
    e=top(abs(c)).max(top(abs(d)))
    ta,la,f=side(m,e,D,u,v,p,K)
    tb,lb,g=side(n,e,D,u,v,[(-1)**i*t for i,t in enumerate(p)],K)
    def hyp(x,y): return (x*x+y*y).sqrt()
    r=hyp(f[0],g[0])
    w=hyp(f[0]+n[0]/2,g[0]+m[0]/2)
    t=hyp(f[1]+n[0]/2*top(p[2]).sqrt(),g[1]+m[0]/2*top(p[2]).sqrt())
    errT=C*((w*w/4+t*t)/4+w*hyp(f[6],g[6])+2*f[2]*g[2]+f[2]*g[3]+g[2]*f[3])
    def fee(f,g,m,n):
        cost=(half+top(p[2]).sqrt())
        weighted=hyp(f[8]+n[0]/2*cost,g[7]+m[0]/2*cost)
        return C*((C*w+r)*f[4]+r*(weighted+g[5]))
    div=[low(half*half-v-p[2]),low(half-p[1]),low(half+p[1])]
    assert all(j>0 for j in div)
    assert all((q+miderr(e)).contains(A(0)) for q,e in zip((ta+tb,la-lb,lb-la),(errT,fee(f,g,m,n),fee(g,f,n,m))))
    return [(q+miderr(e))/p0 for q,e,p0 in zip((ta+tb,la-lb,lb-la),(errT,fee(f,g,m,n),fee(g,f,n,m)),div)]
def verify():
    caps=source()
    domains=[(5.69,7.68,-.554,2.202),(4.92,8.42,.765,4.384),(4.92,8.42,1.747,5.765),(5.27,8.98,2.70,8.518)]
    wanted=[[(.984,1.057),(.942,1.051),(.949,1.054)],[(.980,1.065),(.923,1.053),(.953,1.066)],[(.980,1.046),(.942,1.037),(.969,1.047)],[(.981,1.039),(.947,1.031),(.976,1.039)]]
    ok=True
    for i,(a,b,c,d) in enumerate(domains):
        nx,ny=[(6,2),(9,3),(9,3),(12,4)][i]
        D=split(a,b,nx)
        L=split(c,d,ny)
        row=[]
        for j in range(nx):
            for k in range(ny):
                vals=rectangle(D[j],D[j+1],L[k],L[k+1],caps[5 if i==3 else i],caps[5 if i==2 else i+1])
                row=[m.union(n) for m,n in zip(vals,row)] if row else vals
        print('edge',i,nx,ny,fmt(*(v for x in row for v in (low(x),top(x)))))
        for w,(a,b) in zip(row,wanted[i]):
            if not R(a)<1+w<R(b):
                ok=False
                print('fails',a,b)
        if i==3:
            for x,f,g,(a,b) in zip(row,[11.88,5.01,1.89],[.000047,.000024,.0000069],[(.87,1.16),(.87,1.11),(.94,1.08)]):
                y=1+x+miderr((R('.00667')*R(f)).max(R('.028')*R(g)))
                assert R(a)<y<R(b)
    assert ok
    print('PASS compact')
if __name__=='__main__': verify()
