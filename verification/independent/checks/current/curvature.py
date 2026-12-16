"""Independent endpoint propagation for current sections/supplement-costs.tex S5.5.
Uses only the asserted analytic inequalities, separate from the package programs.
Input constants are finite decimals, read via their decimal strings.
"""
from flint import arb,ctx
ctx.prec=180
def A(x): return x if isinstance(x,arb) else arb(str(x))
def N(x): return float(x.mid())
def lo(*args): return min(x.lower() for x in map(A,args))
def hi(*args): return max(x.upper() for x in map(A,args))
class I:
    def __init__(self,l,r=None):
        self.l=lo(l)
        self.r=hi(l if r is None else r)
        assert self.l<=self.r
    def __add__(self,y):
        y=box(y)
        return I(self.l+y.l,self.r+y.r)
    __radd__=__add__
    def __neg__(self):return I(-self.r,-self.l)
    def __sub__(self,y):return self+(-box(y))
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        y=box(y)
        v=[a*b for a in (self.l,self.r) for b in (y.l,y.r)]
        return I(lo(*v),hi(*v))
    __rmul__=__mul__
    def __repr__(self):return f"[{N(self.l):.5f}, {N(self.r):.5f}]"
    def __pow__(self,n):
        assert n>0 and isinstance(n,int)
        v=[self.l**n,self.r**n]
        if n%2==0 and self.l<=0<=self.r:v.append(A(0))
        return I(lo(*v),hi(*v))
    def mag(self):return hi(-self.l,self.r)
def box(v):return v if isinstance(v,I) else I(v)
PI=arb.pi()
def phi(t): return (-(t**2)/2).exp()/(2*PI).sqrt()
def Q(t): return (t/arb(50).sqrt()).erfc()/2
def integral(w,q):return 5*(Q(q)-Q(q+w))/phi(q/5)
def check(d0,d1,ell,high,amin,Z,*endpoints):
    Z=A(Z)
    d0,d1,ell,high,amin=map(A,(d0,d1,ell,high,amin))
    w1,w2=d0/2+A(1.30),d0/2+A(1.56)
    W1,W2=d1/2+5,lo(9.62,d1/2+A(5.41))
    a=hi(-.96,A(-3.75)+d0/2-A(.6))
    b=lo(21.81,Z+d1/2+A(.6))
    def Lmin(q):return (integral(w1,-q)/integral(W2,q)).log()
    def Lmax(q):return (integral(W1,-q)/integral(w2,q)).log()
    assert Lmin(a)>A(-.64)
    if amin>0:
        assert Lmax(amin)<ell
        a=amin
    assert Lmax(b)<(A(6.75) if N(high)==4.3 else A(4.5) if N(high)==2.4 else high)
    Rq=hi(*(1/integral(w1,-q)+1/integral(w2,q) for q in (a,b)))
    def edge(w,W,a,b):
        t=(3*a+b)/4
        k=integral(w,-t)
        slope=t/25+(1-((2*t-w)*w/50).exp())/k
        def R(q):
            low=k*((q-t)*slope).exp()
            return ((2*q-w)*w/50).exp()*(integral(W,q)/low**3).sqrt()
        return hi(R(a),R(b))
    Rp= edge(w1,W2,a,b)
    Rs= edge(w2,W1,-b,-a)
    left=hi(-3.75,a-d1/2-A(.6))
    O=[I(lo(A(.08)*left,A(.14)*left),A(.14)*Z),
       I(-lo(2.91,A(.14)*(Z+d1)),-A(.08)*(a+d0/2-A(.6)))]
    def M(d,L):return PI*d/4*phi(d/2+L/d)
    def oriented(l,h,i):
        H=d0/2
        b=d0/d1
        T=hi(0,-l)/d0
        S=hi(0,h)/d0
        assert abs(l)<=d0 and abs(h)<=d0
        Y=H+S
        X=Y-b*b*hi(0,-h)/d0
        P=10/(d0*d0+10)
        Q=2/(d0*d0+2)
        r=8/(d1*(d1*d1+10).sqrt())
        e=I(0,((1-2*r)*(X*X-b*b)+(1+2*Y*T)*Q+4*r*Y*P*S)/2)
        g=I(-1,((1-3*r)*(X**3-3*b*b*X)+(3*Y+3*Y**2*T)*Q+9*r*Y**2*P*S)/6)
        f=I(0,((H*H-4*b*b)*Y+H+3*S)/(2*d0))
        j=I(0,((H*H-6*b*b)*Y**2+6*S*Y+3)/(6*d0))
        v=H-T
        assert v>A(2.2) and H>=3*T
        y=v+T
        p2=((y**2-4)*(v+P*T)+y-(3+T*v)*T*(1-P)**2)/2
        p3=((y**2-6)*(P*y**2+(1-P)*v**2)+3-(6+T*v)*T*v*(1-P)**2)/6
        p3p=(2*y*(P*y**2+(1-P)*v**2)+(y**2-6)*(2*P*y+2*(1-P)*v)-(6+2*T*v)*T*(1-P)**2)/6
        al=PI*phi(v)*p2
        be=I(0,PI*phi(v)*hi(p3,p3p/v))
        X=I(lo(0,1-5*al),1.91)
        Y=I(lo(0,1-A(7.5)*al),1.91)
        ch=I(lo(-.60,al*(1-A(2.5)*al)),.1)
        Ga=I(0,(1+(-l).exp())/800)
        U=I(0,.00591)
        o=O[i]
        outer=I(0,.036)*(o-I(1.9,[4.4,4.81][i]))
        shared=I(0,.036)*(o+I(d0/2-A(.6),d1/2+A(.6)))
        t=I(lo(outer.l,shared.l),hi(outer.r,shared.r))
        k=M(d0,l)
        GG=I(0,1/(400*(1-1/d0**2)*(M(d0,-l)*M(d1,-l)).sqrt()))
        def functions(v,opp):
            q=v**2-U
            sp=2*ch*v+be*Y*(3*v**2-U)-2*be*U-8*Ga*v**3-A(22.5)*be**2*v*q
            bh=I(-.48,0) if opp else I(0,.48)
            W=-A(1.64)*U
            hp=(2*W*v+3*bh*q)*(1-4*W-12*bh*v)
            dl=(sp+hp if opp else hp-sp)*I(0,.036)
            H=X*e*v**2+(Y*g-A(7.5)*be*e)*v*q-2*g*U*v-A(11.25)*be*g*q**2
            return dl,H+GG*(I(0,A(.01)*t.mag()**2)-v**4)
        def avg(r,s):
            B=Y*s-A(7.5)*be*r
            return (X*r+B*t)*I(0,.01)-(B+2*s)*U*I(-.1,.1)-A(11.25)*be*s*I(0,A(.01)*t.mag()**2+A(.00591)**2)
        V=I(0,A(.625)*k*(A(.1)*(2*e+3*g*t).mag()+3*A(.00591)*g.mag())**2)
        return functions(outer,False),functions(shared,True),V-avg(e-A(.5)*f,g-A(.5)*j),V+A(.5)*avg(f,j)
    F=[oriented(ell,high,0),oriented(-high,-ell,1)]
    def cost(i,j):
        u=F[i][j][1]+F[i][2]+F[1-i][3]+I(0,1)
        return A(.8)*u.mag()+A(.225)
    D1=A(.065)+F[0][0][0].l
    D2=A(.08)*d0-A(.21)+F[0][1][0].l+F[1][1][0].l-A(.08)*A(.036)*(d1+hi(0,A(.06)*Z-A(.08)*d0))
    D3=A(.065)+F[1][0][0].l
    assert D1>0 and D2>0 and D3>0
    aa=Rp*cost(0,0)**2/D1+Rs*cost(1,0)**2/D3
    bb=Rq*cost(0,1)**2/D2
    dd=Rq*cost(1,1)**2/D2
    print('bounds',*(round(N(k),7) for k in (aa,bb,dd)))
    a0,b0,d2,rho=map(A,endpoints)
    assert aa<a0 and bb<b0 and dd<d2
    assert d0/2-hi(abs(ell),abs(high))/d0>=2
    assert a0<6*(b0*d2).sqrt()
    loss=hi(*(M(d0,0)*(-L*L/(2*d0**2)).exp()*(a0+b0*(-L/2).exp()+d2*(L/2).exp()) for L in (ell, high)))
    assert loss<rho
    print('rounded loss',loss.str(12))
data=[(5.8,6.4,-.64,2.4,0,12,20.02,6.52,5.17,.975),
(5.8,6.1,2.4,3.75,7,10,15.51,5.66,4.29,.976),
(6.1,6.4,2.4,4.5,7,12,17.17,6.55,4.43,.833),
(6.4,8.26,-.64,4.3,0,17,33.57,14.24,7.72,.971),
(6.4,6.75,4.3,6.08,13,17,20.30,10.45,5.19,.987),
(6.75,8.26,4.3,6.75,13,17,28.76,15.77,6.16,.903)]
for row in data: check(*row)
