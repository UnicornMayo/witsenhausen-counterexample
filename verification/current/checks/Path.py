"""Appendix C. Gaussian lattice, binary costs and full integer path search.
Use python3 -B Path.py. An optional argument gives the output path for the integer data.
The default arithmetic uses only the Python standard library.
"""


# Fixed dyadic enclosures. Only Python integers are needed by this backend.
import os
from fractions import Fraction as Q
from math import isqrt,factorial
from functools import lru_cache
BITS=208
ONE=1<<BITS

def up(a,b):
    return -((-a)//b)

class Dyadic:
    __slots__=('lo','hi')
    def __init__(self,n):
        if type(n) is int:self.lo=self.hi=n*ONE
        elif isinstance(n,Q):
            self.lo=n.numerator*ONE//n.denominator
            self.hi=up(n.numerator*ONE,n.denominator)
        elif n=='0 +/- 1e-19':
            self.hi=up(ONE,10**19);self.lo=-self.hi
        else:raise TypeError(n)
    @classmethod
    def box(cls,a,b):
        assert type(a) is int and type(b) is int and a<=b
        x=cls.__new__(cls)
        x.lo=a;x.hi=b
        return x
    def __repr__(self):
        return f'[{self.lo},{self.hi}]*2^-{BITS}'
    def __neg__(self):return self.box(-self.hi,-self.lo)
    def __add__(self,y):
        if type(y) is int:return self.box(self.lo+y*ONE,self.hi+y*ONE)
        return self.box(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self) if type(y) is not int else (-self)+y
    def __mul__(self,y):
        a,b=self.lo,self.hi
        if type(y) is int:
            return self.box(a*y,b*y) if y>=0 else self.box(b*y,a*y)
        c,d=y.lo,y.hi
        P=(a*c,a*d,b*c,b*d)
        return self.box(min(P)>>BITS,-((-max(P))>>BITS))
    __rmul__=__mul__
    def __truediv__(self,y):
        if type(y) is int:
            if y<0:return (-self)/(-y)
            assert y>0
            return self.box(self.lo//y,up(self.hi,y))
        if y.hi<0:return (-self)/(-y)
        assert y.lo>0
        return self.box((self.lo<<BITS)//(y.hi if self.lo>=0 else y.lo),
                        up(self.hi<<BITS,y.lo if self.hi>=0 else y.hi))
    def __rtruediv__(self,y):return Dyadic(y)/self
    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0:return Dyadic(1)
        if n==1:return self
        if n==2:return self*self
        y=self**(n//2)
        return y*y*self if n%2 else y*y
    def __gt__(self,y):return self.lo>(y*ONE if type(y) is int else y.hi)
    def __lt__(self,y):return self.hi<(y*ONE if type(y) is int else y.lo)
    def __le__(self,y):return self.hi<=(y*ONE if type(y) is int else y.lo)
    def max(self,y):return self.box(max(self.lo,y.lo),max(self.hi,y.hi))
    def min(self,y):return self.box(min(self.lo,y.lo),min(self.hi,y.hi))
    def sqrt(self):
        assert self.lo>=0
        return self.box(isqrt(self.lo<<BITS),1+isqrt(self.hi<<BITS))
    def unique_floor(self):
        assert self.lo//ONE==self.hi//ONE
        return self.lo//ONE
    def exp(self):
        # Positive inputs by a degree-27 Taylor polynomial. The tail is
        # at most 2(1/16)^28/28! below a single unit at the chosen scale.
        if self.hi<0:return 1/(-self).exp()
        a=max(abs(self.lo),abs(self.hi))
        n=max(0,a.bit_length()+4-BITS)
        x=self/(1<<n)
        assert max(abs(x.lo),abs(x.hi))<=ONE//16
        # Horner with a positive partial sum. Each step uses two
        # integer multiply-divides, including the division by j.
        u,v=ONE,ONE
        for j in range(27,0,-1):
            assert u>0
            u,v=(ONE+x.lo*(v if x.lo<0 else u)//(ONE*j),
                 ONE+up(x.hi*(u if x.hi<0 else v),ONE*j))
        e=self.box(u-1,v+1)
        for _ in range(n):e=e*e
        return e
    @staticmethod
    @lru_cache(None)
    def pi():
        def atan(a,n):
            y=Dyadic(1)/a
            z=y*y
            v=Dyadic(0)
            for j in range(n-1,-1,-1):v=Dyadic(1)/(2*j+1)-v*z
            assert ONE< (2*n+1)*a**(2*n+1)
            return y*v+Dyadic.box(-1,1)
        return 16*atan(5,46)-4*atan(239,15)

assert 2*ONE < 16**28*factorial(28)
if os.getenv('USE_ARB')=='1':
    import flint
    from flint import arb,ctx
    assert flint.__version__=='0.9.0'
    ctx.prec=BITS
    def unique_floor(x):return int(x.floor().unique_fmpz())
else:
    arb=Dyadic
    def unique_floor(x):return x.unique_floor()
if not __debug__:raise RuntimeError('Use assertions.')

@lru_cache(None)
def seed():
    """One enclosure of exp(-1/1152000000) for both lattices."""
    if arb is not Dyadic:
        return (-arb(1)/1152000000).exp()
    z=Q(-1,1152000000)
    upper=sum(z**j/factorial(j) for j in range(7))
    lower=upper+z**7/factorial(7)
    return Dyadic.box(Dyadic(lower).lo,Dyadic(upper).hi)


# Source costs and local site charges from the Appendix C graph.
from functools import lru_cache
S = 2*10**9
LOW, HIGH = 34*S//100, 48*S//100
L = 480
A = tuple(range(25))
C = (*range(22, 67, 4), 68)
MARK = A+C
N = len(MARK)
H = len(A)
FIRST, LAST = 72, 199

def radius(n):
    # In units of 1/360. Use the larger incident error of this type.
    j=MARK[n if n==H-1 or n==N-1 else n+1]
    return min(1800,max(1524,1960-30*j)) if n<H else 1644-5*j

def graph(t):
    """Store each vertex as (weight, radius, charge, left arm, right arm).
    Each arm contains capped prices, cumulative discounts from .48 and
    its signed discount from .34 on an exterior interval.
    """
    from array import array
    hats,weights,loss,full,rates=t
    def mu(i):
        return hats[abs(i)] if abs(i)<=1600 else 0
    @lru_cache(None)
    def prices(n,tilt):
        if n<H:
            p=tuple(min(HIGH,MARK[n]*(S//200)+i*i*(S//160000)-loss[n][abs(2*i+tilt)])
                    for i in range(321))
        else:
            p=tuple(min(HIGH,c) for c in full[n-H])
        assert min(p)>=-S//100 and max(p[:16])<32*S//100
        assert min(p[269:])>32*S//100 and p[-1]==HIGH
        assert all(p[i]<=p[i+1] for i in range(15,320))
        return p

    def arm(i,n,side):
        p=prices(n,side*min(224,i) if n<H else 0)
        r=radius(n)
        counts=array('q',[0])
        discount=0
        for j in range(1,401):
            m=mu(4*i+side*j)
            u=p[j] if j<=320 else HIGH
            if j<=320: counts.append(counts[-1]+(HIGH-u)*m)
            cap = LOW+S*max(0,2*r-9*j)**2//(25*720**2)
            discount += (LOW-min(u,cap))*m
        return p,counts,discount

    sites={}
    for i in range(L+1):
        row=[]
        for n,mark in enumerate(MARK):
            w=weights[n][i]
            assert w>0
            cov=max(abs(weights[m][i]-w)*abs(MARK[m]-mark)*(S//800)
                    for m in range(max(0,n-1),min(N,n+2)) if (m<H)==(n<H))
            l,r=arm(i,n,-1),arm(i,n,1)
            assert l[0][0]==r[0][0]
            fee=l[0][0]*mu(4*i)-w*mark*(S//200)-cov
            row.append((w,radius(n),fee,l,r))
        sites[i]=row
        if i: sites[-i]=[(w,t,f,r,l) for w,t,f,l,r in row]
    before={}
    total=0
    for i in range(-L,L+1):
        before[i]=total
        total+=sum(mu(4*i+k) for k in range(4))
    assert total<S
    print("Grid",2*L+1,N,"source mass",total,flush=True)
    return sites,before,total

def edge(a,b,k,mass):
    """Cost of source nodes strictly between the two sites."""
    x,R,_,_,l=a
    y,T,_,r,_=b
    if 18*(k+1)>R+T+200:
        z=LOW*mass-l[2]-r[2]
    else:
        lo,hi=15,4*k-15
        p,q=l[0],r[0]
        while hi>lo+1:
            t=(lo+hi)//2
            if p[min(t,320)]<=q[min(4*k-t,320)]:lo=t
            else:hi=t
        z=HIGH*mass-l[1][min(lo,320)]-r[1][min(4*k-hi,320)]
    return z


# Appendix C source integrals on the n/2000 lattice. No erfc evaluations.
from fractions import Fraction as F
M=11012
marks=(*range(25),*range(22,67,4),68)
def lower(x):
    return unique_floor(x*S)
def lattice():
    # H_6 bound 48+15*8+45*2+15=273 using x^(2k)*exp(-x²/2)<=2^k*k!
    assert F(1,5040)+F(1,1440)+F(1,1440)+F(1,4320) < F(1,480)
    # Use a 1/1000 grid plus the 800 odd hat abscissae.
    assert F(5507*273,480*1000**7)<F(4,10**18)
    h=1/arb(2000)
    r=seed()**144
    b=r*r
    c=b*b
    f={0:1/(2*arb.pi()).sqrt()}
    G={0:arb(0)}
    err=40*arb('0 +/- 1e-19')
    area=arb(0)
    def correction(j,d):
        x=j*h
        return x*f[j]*(d**2/12+d**4*(3-x*x)/720)
    for n in range(0,M,2):
        # At iteration n, r is exp(-(2n+1)h²/2).
        if n%10==4 and n<8000:
            f[n+1]=f[n]*r
            G[n+1]=(area*h+correction(n,2*h)+h*(f[n]+f[n+1])/2
                    +correction(n+1,h)-correction(n,h)+err)
        f[n+2]=f[n]*r*r*b
        area+=f[n]+f[n+2]
        r*=c
        G[n+2]=area*h+correction(n+2,2*h)+err
    return f,G

def source():
    f,G=lattice()
    def g(n):
        return G[n] if n>=0 else -G[-n]
    def hat(i):
        j=5*i
        def half(b):
            k=j+5*b
            return (1+i*b)*b*(g(k)-g(j))+400*(f[abs(k)]-f[j])
        return lower(half(-1)+(half(1) if i<1600 else 0))
    def weight(n,m):
        r=(706 if n<25 else 560)-7*m
        return [lower(g(20*i+2*r)-g(20*i-2*r)) for i in range(481)]
    hats=[hat(i) for i in range(1601)]
    W=[weight(n,m) for n,m in enumerate(marks)]
    assert 2*sum(hats)-hats[0]==1999871702
    assert W[-1][480]==1365
    x=F(48,1000)
    assert F(1,2)/(1-x/3)<F(51,100)
    assert (1+x+F(51,100)*x*x)*(1+F(1,1365))<F(105,100)
    print('Source',len(hats)+len(marks)*481,'integers with one weight check',W[-1][480],flush=True)
    return [hats,*W]


# Single rational seed and short Taylor series. Same floors as direct generator.
from functools import lru_cache
B=120
unit=seed
@lru_cache(None)
def grid(N):
    def gaussian(r,last):
        out=[arb(1)]
        q=r*r
        for j in range(last):
            out.append(out[-1]*r)
            r*=q
        return out
    seed=unit()**625
    g=gaussian(seed**64,N*10+480)
    e=1/seed**9216000
    pair=[(u/(1+e*u*u),u) for u in g]
    damping=gaussian(seed**11,N)
    return pair,damping,(2*arb.pi()).sqrt()

def samples(k,N=32,scale=S):
    assert 72<=k<=160 and N>=0
    pair,damping,normal=grid(N)
    D=arb(k)/20
    s=(1+arb(40)/(k-1)).max(arb(k+1)/80-arb(40)/(k+1))
    alpha=(11*(1+s)**2-10)/32000
    assert 0<alpha and alpha<1
    q=arb(1)
    upper=arb(1)
    for j in range(1,7):
        q*=-alpha/j
        upper+=q
    lower=upper-q*alpha/7
    factor=scale*D*D*20000/(20001*12*normal)
    out=[]
    for n in range(-N,N+1):
        masked,full=pair[abs(n*10+k*3)]
        a=factor*damping[abs(n)]
        lo=(unique_floor(a*masked*lower),unique_floor(a*full*lower))
        hi=(unique_floor(a*masked*upper),unique_floor(a*full*upper))
        assert 0<=lo[0]<=lo[1] and lo==hi
        out.append(lo)
    return out


# Exact cubic prices. The endpoint switch is computed once per mark.
from fractions import Fraction as Q
from math import isqrt
from hashlib import sha256

def prices():
    roots=0
    def row(q,r,n,d,scale,step,length):
        nonlocal roots
        T=Q(n,d)
        assert q>r*T
        t=min(T,(q-r*T)/(2*r))
        I=t*(2*q-3*r*t)
        end=(I.numerator-1)//(I.denominator*step)
        vals=[0]
        for j in range(1,min(length-1,end)+1):
            D=q*q-3*r*step*j
            assert D>0
            z=S*(q**3-3*q*D)+1+isqrt(4*S*S*D**3-1)
            vals.append(-(-z//(27*scale*r*r)))
            roots+=1
        for j in range(len(vals),length):
            z=S*n*(step*j*d*d-n*(q*d-r*n))
            vals.append(-(-z//(scale*d**3)))
        return vals
    gain=[row(2078+57*m,1040+160*m,23,50,2000,1,865) for m in A]
    full=[]
    for m in C:
        r=1031-15*m
        vals=row(240+3*r,r,9,5,6000,6,321)
        full.append([j*j*(S//160000)+min(31*S//100,m*(S//200)-v) for j,v in enumerate(vals)])
    def digest(rows):
        return sha256(''.join(' '.join(map(str,r))+'\n' for r in rows).encode()).hexdigest()
    assert digest(gain)=='1eed343d029f77da7935431eafb7c1e22cd7745d80e41449b7276a5475cbf131'
    assert digest(full)=='77bb5731de509b734051ebfcd8693bac56077afd9363809b9750f0233201a323'
    print('Cubics',len(A)*865+len(C)*321,'prices',roots,'stationary roots')
    return gain+full

def check_constants():
    a=Q('.04')
    h0=Q(15,80)
    tau=Q('1.4')
    T=Q('.46')
    assert Q('.31')+a*h0*h0<Q('.32')
    for x in (Q(0),Q('.12')):
        for t in (h0,T):
            assert (Q('1.039')+Q('5.7')*x)*t-(Q('.52')+16*x)*t*t>2*a*(T+tau)
    assert 1+(Q('5.7')-16*T)*T*T>0
    c=Q('1.039')-Q('.52')*T
    assert c==Q('.7998')
    assert -(2*a*tau)**2/(4*(c-a))>Q('-.01')
    den=a+Q('.60')*(Q('1.031')/3-Q('.11'))
    assert den==Q('.1802')
    for h,bar in [(Q(269,80),Q('.32')),(Q(280,80),Q('.34')),(Q(4),Q('.48'))]:
        vals=[Q('.31')+a*h*h,
              a*h*h-(a*(h+tau))**2/c,
              Q('.11')+a*h*h-(a*h)**2/den,
              Q('.34')+a*(h-Q('1.8'))**2]
        assert min(vals)>bar+Q(1,S)
    print('Uniform site bounds passed')


# Equal mesh quadrature for the harmonic likelihood. All costs integral.
WIDTH=65

def outward(x,y,upper):
    # dyadic grid of 32 subintervals per octave
    if x<y:
        b,a=outward(y,x,not upper)
        return a,b
    k=(x//y).bit_length()-1
    v=y<<k
    a=(32*x+(v-1 if upper else 0))//v
    return a<<k,32

class Rate:
    def __init__(self,grid):
        self.terms=[]
        for mask in range(4):
            terms=[(L[mask%2],R[mask//2]) for L,R in zip(grid,reversed(grid))]
            assert len(terms)==WIDTH
            assert all(a>0 and b>0 for a,b in terms)
            self.terms.append([(a,b,a*b) for a,b in terms if a and b])
    @lru_cache(None)
    def __call__(self,x,y,lc,rc):
        xy=x*y
        return sum(xy*z//(x*a+y*b) for a,b,z in self.terms[lc+2*rc])

def build(dump=None):
    src=source()
    check_constants()
    g=prices()
    grid=[samples(k) for k in range(72,160)]
    if dump:
        with open(dump,'w') as f:
            for row in src+g:print(*row,file=f)
            for row in grid:
                for a,b in row:print(a,b,file=f)
    return src[0],src[1:],g[:25],g[25:],[Rate(u) for u in grid]


# Exact grouped forward sweep for the Appendix C integer graph.
from itertools import accumulate
from bisect import bisect_left
from fractions import Fraction

def priced(i,j,k,mass,row,lc,rc):
    base=row(i[0],j[0],lc,rc)
    return edge(i,j,k,mass)+base

R=[radius(n) for n in range(N)]
assert R==sorted(R,reverse=True)
KNOTS=list(range(32,49))
UNIT=S//100
def discounts(sites,hats):
    # d[i][t][m] discounts of the right arm. Use reflection for left arms.
    running=[0]
    for i in range(-4*L-321,4*L+322):running.append(running[-1]+(hats[abs(i)] if abs(i)<=1600 else 0))
    d={}
    for i in range(-L,L+1):
        r=4*i+4*L+322
        vals=[[0]*N for _ in KNOTS]
        for m,a in enumerate(sites[i]):
            p,discount,wing=a[4]
            for t,c in enumerate(KNOTS):
                # The first 15 offsets are cheaper than every cap.
                h=bisect_left(p,c*UNIT,16)-1
                vals[t][m]=discount[h]-(HIGH-c*UNIT)*(running[r+h]-running[r])
        d[i]=vals+[[a[4][2] for a in sites[i]]]
    return d

def solve(t,warm=2,probe=1,small=1):
    hats,weights,_,_,rates=t
    sites,before,total=graph(t)
    cuts={k:[sum(18*(k+1)<=a+b+200 for a in R) for b in R] for k in range(160,200)}
    W={i:[a[0] for a in sites[i]] for i in sites}
    for w in W.values():
        assert all(w[n]>w[n+1] for n in range(N-1) if n!=H-1)
    D=discounts(sites,hats)
    empty=total*LOW
    delta=(S-total)*(S//100)+S*S//40000+S*S//640000
    start=0
    best=empty
    prefix,finish={},{}
    bad=10**20  # Sentinel. The final strict improvement and its witness are checked.
    witness=None
    hp,ls={},{}
    F={}
    order=sorted(range(FIRST,160),key=lambda k:abs(k-130))
    direct=nh=nl=blocks=covered=fine=terms=checks=seeds=0
    prior=[None]*N
    def block(l,r,g,h):
        nonlocal direct,blocks,covered,fine,terms,checks
        if (r-l+1)*(h-g+1)<=small:
            for n in range(l,r+1):
                for m in range(g,h+1):
                    direct+=1
                    relax(n,m)
            return
        blocks+=1
        x0,x1,y0,y1=X[r],X[l],Y[h],Y[g]
        lc,rc=l>=H,g>=H
        p,q=outward(x1,y0,True)
        r0,s0=outward(x0,y1,False)
        assert p*y0>=q*x1 and r0*y1<=s0*x0 and p*s0>q*r0
        x1,y0,x0,y1=p,q,r0,s0
        u=row(x1,y0,lc,rc)
        v=row(x0,y1,lc,rc)
        denominator=x1*y1-x0*y0
        a=(u*y1-v*y0)//denominator
        b=(v*x1-u*x0)//denominator

        cutoff=-1 if test and i<=0 and lc else limit
        def bound(s,c):
            nonlocal terms,checks
            A,B=U[s],V[s]
            v=min(A[n]+a*X[n] for n in range(l,r+1))
            w=min(b*Y[m]-B[m]-(max(inc[m],bad-tail[m]) if m>cutoff else max(inc[m],target-tail[m]) if target else inc[m]) for m in range(g,h+1))
            terms+=r-l+h-g+2
            checks+=1
            return v+w+c*mass>=65
        if 18*(k+1)<=R[r]+R[h]+200 or bound(-1,LOW):
            if 18*(k+1)>R[l]+R[g]+200:
                covered+=(r-l+1)*(h-g+1);fine+=1
                return
            d=min(2*k,320)
            c=max(32,(I[(l+r)//2][4][0][d]+J[(g+h)//2][3][0][d]+UNIT)//(2*UNIT))
            if bound(c-32,c*UNIT):
                covered+=(r-l+1)*(h-g+1);fine+=1
                return
            for k1 in range(1,probe+1):
                if ((c-k1>=32 and bound(c-k1-32,(c-k1)*UNIT)) or
                    (c+k1<=48 and bound(c+k1-32,(c+k1)*UNIT))):
                    covered+=(r-l+1)*(h-g+1);fine+=1
                    return
        if r-l>=h-g:
            mid=(l+r)//2
            block(l,mid,g,h);block(mid+1,r,g,h)
        else:
            mid=(g+h)//2
            block(l,r,g,mid);block(l,r,mid+1,h)

    def relax(n,m):
        nonlocal bad,witness
        q=prefix[i][n]+priced(I[n],J[m],k,mass,row,n>=H,m>=H)
        if target:assert q+tail[m]>=target
        if q<inc[m]:
            inc[m]=q
            arg[m]=(k,n)
        if test and (m>limit or (i<=0 and n>=H)) and q+tail[m]<bad:
            bad,witness=q+tail[m],(i,n,j,m)

    for j in range(-L,L+1):
        if j-200>=-L:
            start=min(start,finish[j-200]-empty)
        J=sites[j];V=D[-j];Y=W[j]
        inc=[start+LOW*before[j]-b[3][2] for b in J]
        arg=[None]*N
        tail=prefix[-j] if j>0 else None
        for k in range(160,min(LAST,j+L)+1):
            i=j-k
            mass=before[j]-before[i]-(hats[abs(4*i)] if abs(i)<=400 else 0)
            for m,u in enumerate(cuts[k]):
                arm=J[m][3]
                if u:
                    q,n=hp[i][u-1]
                    q+=HIGH*mass-arm[1][320];nh+=1
                if u<N:
                    z,v=ls[i][u]
                    z+=LOW*mass-arm[2];nl+=1
                    if not u or z<q:q,n=z,v
                if q<inc[m]:inc[m]=q
                if j>0 and i<=150 and q+tail[m]<bad:
                    bad,witness=q+tail[m],(i,n,j,m)
        if warm:
            # Any feasible incumbent suffices. Previous minimizers only guide the order.
            for m,prev in enumerate(prior):
                if prev is None:continue
                pk,n=prev
                for k in range(pk,min(160,pk+warm)):
                    i=j-k
                    z=before[j]-before[i]-(hats[abs(4*i)] if abs(i)<=400 else 0)
                    q=prefix[i][n]+priced(sites[i][n],J[m],k,z,rates[k-FIRST],n>=H,m>=H)
                    seeds+=1
                    if q<inc[m]:inc[m]=q;arg[m]=(k,n)
        for k in order:
            i=j-k
            if i< -L:continue
            row=rates[k-FIRST]
            mass=before[j]-before[i]-(hats[abs(4*i)] if abs(i)<=400 else 0)
            test=j>0 and i<=150
            limit=N
            target=0
            if test:
                # Net prices in millionths for four classes of prescribed gaps.
                p=((167030 if k<=126 else 166900 if k==127 else 0) if i<=95 else
                   (166934 if k<=123 else 166850 if k==124 else 0))
                if p:target=p*(S*S//10**6)+delta
                limit=H-1 if i<=95 else H if i<=120 else H+2
                if not (123 if i<=120 else 117)<=k<=(137 if i<=0 else 143 if i<=120 else 150):
                    limit=-1
            X=W[i];I=sites[i];U=F[i]
            if k>=84:
                block(0,H-1,0,H-1);block(0,H-1,H,N-1);block(H,N-1,0,H-1)
            block(H,N-1,H,N-1)
        prior=arg
        P=prefix[j]=[v+b[2] for v,b in zip(inc,J)]
        if j+72<=L:F[j]=[[v-r for v,r in zip(P,ds)] for ds in D[j]]
        if j+160<=L:
            hp[j]=list(accumulate(((P[n]-J[n][4][1][320],n) for n in range(N)),min))
            ls[j]=list(accumulate(((P[n]-J[n][4][2],n) for n in reversed(range(N))),min))[::-1]
        wing=LOW*(total-before[j]-(hats[abs(4*j)] if abs(j)<=400 else 0))
        finish[j]=wing+min(v-b[4][2] for v,b in zip(P,J))
        best=min(best,finish[j])
    span=min(empty,min(finish[i] for i in range(-L,151)))
    left=list(accumulate((finish[i] for i in range(-L,151)),min))
    long=min(left[min(j-200,150)+L]+finish[-j]-empty for j in range(L+1))
    delta=(S-total)*(S//100)+S*S//40000+S*S//640000
    net=tuple(v-delta for v in (best,span,long,bad))
    assert witness is not None and direct+covered+(199-160+1)*(961*2-199-160)//2*N*N==139061266
    print("direct, grouped, seed, rectangles, leaves, cap tests, linear terms",direct,covered,seeds,blocks,fine,checks,terms)
    print("high and low lookups",nh,nl)
    print("Net minima",*net,"witness",witness)
    M,V=net[0],min(net[1:])
    upper=16692231009566*(S*S//10**14)
    probability=Fraction(V-upper,V-M)
    print("Passing probability bound",probability)
    assert M<upper<V and M>S*S*1665//10000 and V>S*S*167//1000
    assert net==(666133533718879534,670407590313799669,669216139592311199,668136159851715674)
    assert probability>Fraction(2231,10000) and upper-M<Fraction(389,10**6)*S*S

    assert direct+covered==93921826 and nh==1024543 and nl==895011
    # Every failed short edge has net cost >= V, which dominates all four
    # targets. All nonfailing edges were checked directly against the targets.
    assert V*10**6>=167030*S*S
    for m,p,q,h,s,jump in [(126,167030,166900,35,955,601),(123,166934,166850,75,953,577)]:
        d=(m+Fraction(p*S*S-upper*10**6,(p-q)*S*S))/20
        assert d>Fraction(6341 if m==126 else 6156,1000)
        assert Fraction(s,1000)*(d-Fraction(h,760))>Fraction(jump,100)
    print("Four spacing price tests and optimal jumps 6.01 and 5.77 passed")
    print("Price cache",Rate.__call__.cache_info())
    return prefix,finish

if __name__=='__main__':
    import sys
    tt=build(dump=sys.argv[1] if len(sys.argv)>1 else None)
    solve(tt)
    print("PASS")
