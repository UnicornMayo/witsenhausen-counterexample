"""One log-odds variable and common conditional ranks. See Early.tex."""
import os
if not __debug__ or 'WITS_SHARED_SLOT_FD' not in os.environ:
    raise RuntimeError("Use the shared solver slot with assertions enabled.")
from flint import arb as A, arb_mat as AM, arb_poly as AP, ctx
from math import comb, factorial
from hashlib import sha256
from pathlib import Path
import flint
ctx.prec=208

def n(x):return x if type(x)==A else A(str(x))

def row(s):return [n(x) for x in s.split()]

def show(*xs):print(*(x.str(10) if type(x)==A else x for x in xs),flush=True)
pi=A.pi()

def phi(x):return (-x*x/2).exp()/(2*pi).sqrt()

def Q(x):return (x/A(2).sqrt()).erfc()/2

def q(x):return Q(x/5)
Z=A(0); ONE=A(1);pm=A(0,1)

def mag(x):return x.abs_upper()

def PS(x):return x.max(Z)

def sq(x):return x*x

def demand(test,msg):
    if not test: raise ArithmeticError(msg)
# Laurent polynomials on the circle. x=(2+t+t^(-1))/4.
M=16
NBER=M
JET=16

def cb(n,r):return comb(n,r) if 0<=r<=n else 0

def transform(j,k):
    return A(sum((-1)**(k-r)*comb(2*k,2*r)*cb(NBER-k,j-r) for r in range(k+1)))/comb(NBER,j)
BER=AM([[transform(j,k) for k in range(M+1)] for j in range(NBER+1)])
O=AP([Z]*M+[ONE])

def norm(v):return sum(map(mag,v.coeffs()),Z)

class P:
    def __init__(self,v,e=Z):
        self.v=v if type(v)==AP else O*v
        self.e=e
        self.c=self.v[M]
    def bern(self):
        u=BER*AM([[self.c]]+[[self.v[M-i]+self.v[M+i]] for i in range(1,M+1)])
        err=pm*self.e
        return [u[j,0]+err for j in range(NBER+1)]
    def box(self):
        b=self.bern()
        return min(x.lower() for x in b).union(max(x.upper() for x in b))
    def norm(self):return norm(self.v)+self.e
    def __add__(self,y):
        if type(y)!=P:return P(self.v+O*y,self.e)
        return P(self.v+y.v,self.e+y.e)
    __radd__=__add__
    def __neg__(self):return P(-self.v,self.e)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        if type(y)!=P:return P(self.v*y,self.e*mag(n(y)))
        v=(self.v*y.v).coeffs()
        e=self.e*y.norm()+y.e*norm(self.v)+sum(map(mag,v[:M]+v[3*M+1:]),Z)
        return P(AP(v[M:3*M+1]),e)
    __rmul__=__mul__
    # An arbitrary Newton candidate is sufficient. Only its residual is used.
    def pure(self):return P(self.v)
    def uni(self,terms,rem):
        return (self-self.c).uni0(terms,rem)
    def uni0(self,terms,rem):
        h=self;z=P(terms[-1])
        for a0 in terms[-2::-1]:z=z*h+a0
        return P(z.v,z.e+mag(rem))
    def inv(self):
        low=self.box().lower()
        demand(low>0,'reciprocal')
        z=P(1/self.c)
        for i in range(6): z=(z*(2-self*z)).pure()
        return P(z.v,(1-self*z).norm()/low)
    def __truediv__(self,y):return self*(y.inv() if type(y)==P else ONE/y)
    def __rtruediv__(self,y):return self.inv()*y
    def exp(self):
        u=self.c.exp();r=(self-self.c).norm()
        return self.uni([u/factorial(i) for i in range(JET)],u*r.exp()*r**JET/factorial(JET))
    def log(self):
        c=self.c;h=(self-c).norm()/c
        demand(c>0 and h<1,'log')
        return self.uni([c.log()]+[(-1)**(i+1)/(i*c**i) for i in range(1,JET)],h**JET/(JET*(1-h)))
    def sqrt(self):
        low=self.box().lower()
        demand(low>0,'sqrt')
        z=P(1/self.c.sqrt())
        for i in range(7):z=(z*(3-self*sq(z))/2).pure()
        v=(self*z).pure()
        m=v.box().lower()
        demand(m>0,'root')
        return P(v.v,(self-v*v).norm()/(low.sqrt()+m))

def var(lo,hi):return P(AP([Z]*(M-1)+[(hi-lo)/4,(lo+hi)/2,(hi-lo)/4]))

def raw(y):
    r=5*Q(y/5)/phi(y/5)
    return r,25-y*r,25*r-y*(25-y*r)

class Tail:
    def __init__(self,T):
        self.t=T
        self.h=1/raw(T)[0]
        self.m=25*self.h-T
        self.M=25-T*self.m
    def at(self,u):
        c=u.c;t=self.t+c;r,h,H=raw(t)
        p=self.h*(-(self.t+c/2)*c/25).exp()
        A0=[p];A1=[p]
        for k in range(1,JET):
            A0.append((-t*A0[-1]-(A0[-2] if k>1 else Z))/(25*k))
            A1.append(( t*A1[-1]+(A1[-2] if k>1 else Z))/(25*k))
        b=(u-c).norm()
        demand(t>0,'moment')
        rem=mag(p*((t+b/2)*b/25).exp()-sum(x*b**k for k,x in enumerate(A1)))
        J=u.uni([h*p,-r*p]+[x/((k+1)*(k+2)) for k,x in enumerate(A0)],rem*b*b/2)
        K=u.uni([H*p,-2*h*p,r*p]+[-2*x/((k+1)*(k+2)*(k+3)) for k,x in enumerate(A0)],rem*b**3/3)
        return J,K
# Cayley series of the Gaussian half moments. Compute three coupled rows.
HALF=8
def cayley(c):
    h=[[Z]*HALF for i in range(3)]
    h[0][0]=Q(c)/phi(c)
    for k in range(HALF):
        for i in (1,2):
            u=h[i-1]
            v=h[i]
            s=(ONE if k==0 else Z) if i==1 else h[0][k]
            v[k]=s-c*(u[k]+(u[k-1] if k else Z))
            if k:v[k]+=2*v[k-1]
            if k>=2:v[k]-=v[k-2]
        if k+1<HALF:h[0][k+1]=h[0][k]-2*c*h[1][k]/(k+1)
    return h

def half(y):
    c=y.c.mid()
    w=(y-c)/(y+c)
    r=w.norm()
    demand(c>0 and r*(HALF+3)<HALF+1,'positive Mills argument')
    h=cayley(c)
    result=[]
    power=P(ONE)
    for j in range(3):
        power=power*(1-w)
        tail=comb(HALF+j,j)*factorial(j)*r**HALF/(c**(j+1)*(1-r*(HALF+j+1)/(HALF+1)))
        result.append(power*w.uni0(h[j],tail))
    return result

def harmonic(t,L):
    v=[P(Z) for j in range(3)]
    e=L/t
    for sign in (-1,1):
        u=[P(Z) for j in range(3)]
        for i,w in enumerate(weights):
            for j,x in enumerate(half(t/2+sign*e+i*t)):u[j]+=w*x
        for j in range(3):
            r=sign**j*u[j]
            v[j]+=P(r.v,r.e+2*r.norm()/(den-2))
    f=t*t*phi(t/2-e)*v[0]
    M2=L*L+(2*L*t*v[1]+t*t*v[2])/v[0]
    return f,t/4-1/t-M2/(t*t*t)
# Half moments for the binary experiment. Relative error attached separately.
from binary_overlap import coef,den
weights=[A(k)/den for k in coef]

def proposal(x,L):
    a=x-4;b=L-n('4.5')
    return n('6.94')+a/5+n('.24')*b-sq(b)/200+sq(a-b/4)/50
p,a,omega,tau,Y=row('.17 .04 .986 1.009 9.12')

B,mult,P0=row('.03655 .984 .34')

def level(L):
    y=L-n('4.5')
    return n('6.355')+n('.312')*y-n('.014')*sq(y)

def odds(T,b):return (q(T-b)/q(T)-1).log()

def loss(l):return n('.386')**2*((n('3.416')+n('.19')*l)**2+1)/8

def beta(y,R,L):
    x=y-25*n('.047')*(n('3.416')+n('.19')*L)
    return n('.047')*(5*(phi(x/5)-phi((x+R)/5))-x*(q(x)-q(x+R)))/(q(x-n('2.08'))-q(x+R))
bet=n('.055')

def branch_debit():
    # Matched branch price. Only the second moment and two one-sided
    # density bounds of the hyperbolic secant law are needed.
    d,v,L=row('6.10 .0375 .52')
    assert n('.386')**2/4<v
    k=ONE/2-n('.153')
    s=2*v/d**2
    C=v/2*(pi**2/(2*d**2)+v*L**2/(2*(1-v))).exp()
    assert 0<s<k and L*L<n('.303') and (L-2/d)**2+pi**2/d**2<n('.303')
    for x,b in ((Z,pi**2/(2*d*d)),(L,n('.303'))):
        val=(s*(-A(2)).exp()).exp()*(1+s*(-k*x*d).exp()/(pi*k*(k-s))+C*b)
        show('matched offset and price multiplier',x,val)
        assert val<n('1.0086')<tau

def interfaces():
    # Scalar implications of the incoming gaps, slope and movement premises.
    assert (1-n('.039573'))*n('5.70')-(n('.132')-n('.039573'))*n('4.19')>n('5.08')
    for L,h,r in (row('.04619 4.19 4'),row('.039675 4.36 4.40')):
        assert L*(h+r)<n('.386') and L*h<n('.201')
    for p0,d,h,r,g,R in (row('5.10 8.06 2.08 4.36 4.92 4.15'),row('5.45 8.60 2.28 4.61 5.27 4.40')):
        assert n('.038')*(p0-h)**2>p+a*h*h and n('.038')*r*r>p+a*(d-r)**2
        assert d-p0<n('3.16') and p0-n('.039675')*R>g
    assert n('.039609')*(n('3.876')+n('4.40'))<n('.328')
    assert n('.039609')*n('3.876')<n('.154')
    print("PASS gap, movement, width and short-side arithmetic given H63 and extension inputs")

def universal():
    c=n('3.30'); w=c.sqrt(); b=(c-1).sqrt(); C=n('.282')
    assert -2+4*b*Q(b)/phi(b)>c*n('.335')
    b2=A(2).sqrt()
    assert -2+4*b2*Q(b2)/phi(b2)>n('1.031')
    for end,extra,cap in [row('9.12 .90 .01372'),row('9.60 0 .01403')]:
        for t in (n('4.40'),end):
            for l in row('1.25 8.70'):
                debit=n('.075')*(PS(ONE/2-(n('3.03')+n('.19')*l)/t+(l+extra)/(t*t))+4/(pi*t*t))
                assert debit<cap
    # Pair.py checks the three-action bound (94-8d)/30 for total distance d.
    assert n('4.40')-n('.201')>n('3.60') and n('9.12')+bet<n('9.20')
    print("PASS three-action distances, relative losses and differential comparisons")
    assert pi/(2*A(3).sqrt())<n('.91')
    S,r,t=row('5.85 .55 .91')
    c1=1/(1/B-1/a); h=2*B*S
    ratio=C*(1-(w*r).cos())/sq(r)
    slope=C*w*(w*r).sin()
    cap=C-h*t+sq(h)/(4*c1)
    show("cosine ratio, slope and cap margin",ratio,slope,cap)
    assert ratio>n('.42785') and n('.42785')>c1
    assert slope>n('.43082') and n('.43082')>h
    assert cap>0 and 2*c1*t>h and h>n('.111')
    assert w*r<pi/2 and w*t>pi/2 and w*t<pi
    assert n('7.98')/4-1/n('7.98')>n('1.8') and n('8.81')+1/n('1.8')<n('9.60')
    assert odds(n('10.25'),n('4.83'))>n('1.25')+loss(n('1.25'))
    assert n('.386')**2*n('.19')*(n('3.416')+n('.19')*n('8.71'))/4<1

def check_levels():
    # On 1.25 <= L <= 9.43 the first three comparisons need only
    # endpoint algebra. The height uses the same full-interval price as below.
    low,high,l=row("5.18 8.80 4.40")
    for x in row("1.25 9.43"):
        s=level(x)
        assert low<s and s<n('7.56')
        assert x*x+10<n(".24")*sq(n("7.2"))*(3*s-n("14.4"))
        assert n(".312")-n(".028")*(x-n("4.5"))>0
    assert sq(n(".072"))<4*n(".009")*n(".324")
    assert n('6.94')+n('.601')/5+n('.24')*n('4.93')+sq(n('1.305')+n('4.93')/4)/50<high
    assert 1/low+n('.24')<n('.44')
    for s in (low,high):
        k=s/4-n(".44")
        assert k>0 and P0*k>2*a*(s-n('2.695'))
        assert ONE/4+1/(l*s)+n(".24")*(s+2*l)/sq(l)<ONE/2
        assert 2*sq(k)>1+2*k*(s-l)/3 and 4*k>2*(s-l)/3
    L=var(n('1.25'),n('8.53'))
    F=mult*harmonic(level(L),L)[0]
    show("height on full interval",F.box().lower())
    assert F.box()>n(".3446")

def occupation(V,z,L,d,U,R):
    h,_=V.at(R)
    al=1-(V.m-h)/R
    demand(R.box()>2 and al.box()>(-n('.9')).exp() and al.box()<1,'weight')
    D=L-al.log();s=proposal(z,D)
    f,km=harmonic(s,D)
    F=omega*f
    k=F*km
    D0=al*(F+k*(s-z-R)-p-sq(k-2*a*R)/(4*a))
    cap=n('.092')
    demand((D0-cap*al).box()<0,'cap')
    C=cap/R
    res=p-U-a*(d-z-R)*(d-z+R-2*V.m)
    Z0=Y-z;w=Z0-R
    g=p-a*w*w;k=2*a*w-C
    demand(k.box()>0 and w.box()>0,'join slope')
    _,HZ=V.at(Z0)
    res-=a*HZ
    t=R-g/k
    demand(t.box()>0,'join')
    h1,_=V.at(t)
    delta=(w-(p/a).sqrt()).box().upper().max(Z)
    demand(delta<n("1.02") and (Z0-(p/a).sqrt()).box()<n("4.364"),"join cap")
    assert 2*a*n("1.02")*(n("4.364")-n("1.02"))<3*cap
    return res-k*h1-C*h,D0

def space(V,z,L,d,U,W,intercept,G,xi):
    K=level(L)
    demand((W-z).box()<n('5.93') and (W-z-G/(2*B)).box()>0,'radius')
    demand((intercept+B*sq(W-K)).box()<P0 and (W-K).box()>0,'remote join')
    w=W-z;t=K-z;R=w-G/(2*B)
    _,H=V.at(R)
    res=intercept+B*(sq(w)-2*w*V.m+V.M-H)-a*(sq(d-z)-2*(d-z)*V.m+V.M)-U
    c=P0+a*sq(t)-intercept-B*sq(w);m=2*B*w-2*a*t
    demand(m.box()>0,'speed')
    # Lower the intercept only in the debit. The root stays positive.
    c=c-(PS(c.box().upper())+n('.000001'))*sq(xi)
    demand(c.box()<0,'spacing intercept')
    x=(-2*c)/(m+(sq(m)-4*(a-B)*c).sqrt())
    h1,H1=V.at(x)
    debit=-c-m*V.m-(a-B)*V.M+(a-B)*H1+(m+2*(a-B)*x)*h1
    return res-debit

def support(g):
    # Highest lower line at x=0 with x=1 fixed to the final coefficient.
    b=[x.lower() for x in g.bern()]
    r=b[-1]
    l=min(((NBER*v-i*r)/(NBER-i)).lower() for i,v in enumerate(b[:-1]))
    return l,r

def lower_of_lines(gs):
    return tuple(min(v) for v in zip(*map(support,gs)))

def earlier(T,s,L):
    # s is least sum of translated cut and conditional mean in the row.
    j=proposal(s,L)+n("4.92")
    h=j/2+q(T).log()/j
    demand(h.box()>3 and (j-h).box()>3,"fee")
    return phi(h)*(j*j/h+j*j/(j-h)+4/h)
def curve(start,end,L):
    r=[ONE/5+(s-4-(L-n("4.5"))/4)/25 for s in (start,end)]
    d=[proposal(s,L) for s in (start,end)]
    for x in d:
        off=(x/2+L/x-n("3.03")-n(".19")*L).box()
        demand(x.box()>n("6.1") and x.box()<n("8.8") and off>0 and off<n(".52") and (L-n(".153")*x*x).box()<0,"trial")
    f0,k=harmonic(d[0],L);f1,_=harmonic(d[1],L)
    Q0=ONE/4+1/sq(d[0])+3*(sq(L)+10)/sq(sq(d[0]))
    demand(r[0].box()>0 and r[1].box()<1 and k.box()>0 and (2*sq(r[0])*k-a).box()>0,"deriv")
    qd=d[0]-start-(sq(r[0])-2*r[0])/(2*a)
    def quad(F,x,y):
        return 3*a*(x+y)-3*a*x*y-2*a*a*qd+tau*F*(a*k-x*y*(sq(k)-Q0))
    C=max(quad(f,x,y).box().upper() for f in (f0,f1) for x,y in ((r[0],r[0]),(r[0],r[1]),(r[1],r[1])))
    show("C",C)
    return C

# Combine each mean pair at fixed radius node, offset and log odds endpoint.
def triple(g,c,l):
    f,h=g[0][l],g[1][l]
    middle=f.min((f+h-c)/2)
    return [f,middle,middle.min(h)]
def combine(rows,C,dr,od):
    # Use two adjacent radii. The conditional location mean has
    # Bernstein weights 1-u,u. At fixed offset and center ordinate
    # v=0..3 the lower price has degree two in u.
    ct=C*sq(n('.256'))/2
    cv=C*sq(dr)/2
    def at(k,j,i,v):
        value=Z
        for d in (0,1):
            if 0<=v-d<=2:
                l,h=[p[v-d] for p in rows[k][i]]
                value+=A(v if d else 3-v)/3*(h+(l-h)*od[j][d])
        return value
    def offset(k,j,x,v):
        a,b=at(k,j,0,v),at(k,j,1,v)
        return a if x==0 else b if x==2 else (a+b-ct)/2
    def least(k,v,x):
        f=lambda i,j:offset(k+i,k+j,x,v)
        a,c=f(0,0),f(1,1)
        b=(f(0,1)+f(1,0)-cv)/2
        if b>=a or b>=c:
            return a.min(c)
        assert b<a and b<c
        return (a*c-b*b)/(a+c-2*b)
    return min(least(k,v,x).lower() for k in range(len(rows)-1)
                for v in range(4) for x in range(3))

def test(i,K):
    y,Y1,R,D,h0=row('7.50 15.20 4.15 8.06 5.63' if i==0 else '15.20 23.30 4.40 8.60 8.53')
    W0=D-bet
    h=n('2.75');dr=R-h
    t=y+h;T=Y1+R
    lo=odds(t,h+n('2.08'));lo=lo-loss(lo);hi=odds(T,R+n('4.36'));L=var(lo,hi)
    start=h-bet+Tail(Y1+h).m
    end=R+n(".201")+Tail(y+R).m
    show("row",i+1,"L",lo,hi,"s",start,end)
    def F(r,Y):return (q(Y-n("4.36"))/q(Y+r)).log()
    od=[[(F(R,Y1)-F(r,Y))/(hi-lo) for Y in (Y1,y)] for r in (h+dr*k/K for k in range(K+1))]
    C=n('.035') if i==0 else n('.030')
    assert C>curve(start,end,L)

    assert beta(y,R,h0)<bet and lo>n("1.25") and hi<h0 and hi>lo
    show('upper derivative of conditional location mean',Tail(T).h*Tail(T).m)
    assert K==2
    for ds in od:
        for x in ds:assert x<1

    A0=mult*harmonic(P(W0),L)[0]
    G=A0*(W0/4-1/W0)
    demand(A0.box()<n('.053') and G.box()<n('.111') and G.box()>0,'remote line')
    gains=[[],[]]
    least_alpha=ONE
    for k in range(K+1):
        r=h+dr*k/K
        V=[Tail(Y1+r),Tail(y+r)]
        fee=earlier(Y1+r,start,L)
        cm=C*sq(V[1].m-V[0].m)/2
        for a0 in gains:a0.append([])
        for off in (Z,n('.256')):
            W=P(W0+off)
            z=P(r+off-bet)
            ds=[proposal(z+v.m,L) for v in V]
            R0=proposal(z,L+n('.5'))-z
            Ra=R0*n('1.02')
            a0=1-(V[1].m-V[1].at(Ra)[0])/Ra
            least_alpha=least_alpha.min(a0.box().lower())
            prices=[tau*harmonic(d,L)[0]+fee for d in ds]
            a1,b1=occupation(V[0],z,L,ds[0],prices[0],Ra)
            a2,b2=occupation(V[1],z,L,ds[1],prices[1],Ra)
            oc=[lower_of_lines([a1+b1,a1+b2]),support(a2+b2)]
            sp=[support(space(v,z,L,x,U,W,A0-G*(W-W0),G,(L-lo)/(hi-lo))) for v,x,U in zip(V,ds,prices)]

            for g,buf in zip((oc,sp),gains):
                # Clamp each upper-odds ordinate before taking a center chord.
                g=[(l,min(l,h)) for l,h in g]
                buf[-1].append([triple(g,cm,l) for l in (0,1)])
    show('node taper lower',least_alpha)
    assert least_alpha>n('.408') and n('.408')>(-n('.90')).exp()
    for val,buf in zip(('occupation','spacing'),gains):
        lower=combine(buf,C,dr*Tail(T).h*Tail(T).m/K,od)
        show(val,"adjacent radii",K,lower)
        if val=='occupation':
            assert lower>n('.00099' if i else '.00131')
            return_value=lower
        else:
            assert lower>n('.00401' if i else '.00432')
    return return_value

if __name__=='__main__':
    print(Path(__file__).name,sha256(Path(__file__).read_bytes()).hexdigest(),'flint',flint.__version__,'bits',ctx.prec)
    print("odds degree",M,"Taylor terms",JET,"reciprocal terms",len(weights),"half terms",HALF)
    interfaces();branch_debit();universal();check_levels()
    lower=min(test(i,2) for i in (0,1))
    assert lower>n(".00085")
    c=n(".00085")-n(".00025439")
    assert c>p*n(".0035")
    assert c>(p-n(".1690"))*(1-(-n(".90")).exp())
    # At a minimum the mass bound uses the identity .00085 = .17 times .005.
    assert n(".00085")>(p-n(".1686"))*(1-(-n(".90")).exp())
    print("PASS 3 radius nodes, charged > .00099, spacing failure > .00401")
    print("PASS mass > .0035 and center error < .1690 with allowance, > .005 and < .1686 at a minimum")
