"""Fifth center by quadratic lower supports and four signs.
Scalar Arb inequalities only. No trial panels are imported.
"""
from flint import arb as R,ctx
import os
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=192
def n(x):return R(str(x))
one=R(1);p=R.pi()
def lo(x):return x.lower()
def hi(x):return x.upper()
def rad(x):return R(0,x)
def phi(t):return (-t*t/2).exp()/(2*p).sqrt()
def Q(t):return (t/R(2).sqrt()).erfc()/2
def q(x):return Q(x/5)
def den(x):return phi(x/5)/5
def show(name,*values):print(name,*[v.str(13) for v in values])
def moments(x):
    m=25*den(x)/q(x)
    return m-x,25-x*(m-x)
def pol(r):
    # T_r(1+2w)
    T=[1];U=[1,2]
    for j in range(1,r):
        T,U=U,[2*((U[k] if k<len(U) else 0)+2*(U[k-1] if k>0 else 0))-(T[k] if k<len(T) else 0) for k in range(j+2)]
    return sum(U),[x*(-1)**i for i,x in enumerate(U)]
def f(d,L):
    m,T=pol(9)
    V=[m-T[0]]
    for x in T[1:-1]:V.append(-x-V[-1])
    assert -T[-1]==V[-1]
    c=d/2-L/d
    assert c>0
    def moments0(q):
        out=[R(0) for j in range(3)]
        for i,x in enumerate(V):
            u=q+i*d
            y=Q(u)/phi(u)
            z=1-u*y
            for j,a in enumerate((y,z,y-u*z)):out[j]+=x*a
        return [x/(m+rad(1)) for x in out]
    l= moments0(c)
    r= moments0(d-c)
    z=l[0]+r[0]
    m1=(r[1]-l[1])/z
    m2=(r[2]+l[2])/z
    u=L/d
    return d**2*phi(c)*z,1/d-d/4+(u**2+2*u*m1+m2)/d,n(".5")-(u+m1)/d
a=n(".04");C=n(".217");L0=n("9.025");K=n("9.035")
eta=n(".63");W=n("8.79");D=n("8.08")
H=n(".425")
Z0=n("3.91765");Z1=n("4.398")
T0=n("31.66");T1=n("32.52")
V=n(".000862");w=n(".24")
def inputs():
    assert den(T1)/q(T1)<n("1.34")
    assert den(T0)/q(T0)>n("1.29")
    z0=n("4.14635629")+n(".04701")*rad(n(".06"))
    l0=n("9.02546627")+n(".46110")*rad(n(".06"))
    bottom=lo(l0)-n(".01")-n("1.34")*(hi(z0)-Z0+n(".008"))
    top=hi(l0)+n(".01")+n("1.34")*(Z1-lo(z0)+n(".008"))
    show("L hull",bottom,top)
    assert bottom>n("8.66") and top<L0+H
    # upper bound on preceding report
    cap=V*(((n("7.3")*w).exp()-1)/w+w/2)*(V/2).exp()
    show("report upper",cap)
    assert cap<n(".018")
    assert (1-n(".018")/n("5.7"))**2*(-V/2).exp()>n(".993")
    assert R(10)**2*(L0+H).exp()*Q(n("7.3"))<n(".000001")
def high():
    values=[]
    for h in [-H,H]:
        L=L0+h-eta.log()
        W=K+C*h
        # derivative negative down to d=5.70-.217(.85) for low L endpoint
        E=L**2+p*p
        left=n("5.70")+C*(h-H)
        T=n("7.3")
        def start(d):return 1/d-d/4+E/d**3+2/(W-d)
        show("derivative upper",left,start(left),start(T))
        assert start(left)<0 and start(T)<0
        curv=2/(W-T)**2-1/T**2-n(".25")-3*E/T**4
        assert curv>n(".15")
        test=n("7.84")+C*h
        F,g,G=f(test,L)
        alpha=eta*n(".993")*F/(W-test)**2*(-(g+2/(W-test))**2/(2*curv)).exp()
        show("quadratic lower",curv,g+2/(W-test),alpha)
        values.append(lo(alpha))
    alpha=values[0].min(values[1])
    return 1/(25+1/alpha)
def low():
    F,g,G=f(W,L0)
    F1=f(W,L0+H)[0]
    assert (W/4-1/W)*F1<n(".096")
    assert F1<n(".046")
    assert (n(".5")-(L0+H)/W**2)**2>1/W**2
    E=(L0+H)**2+p**2
    assert 1/W-W/4+E/W**3<0
    assert W**2/16-n(".75")-(n(".5")+1/W**2)*E/W**2>0
    assert (R(4)/13*(1-(2*n(".56")).cos()))>n(".17")
    assert (R(4)/13-n(".046"))*(1-(2*n(".56")).cos())>n(".47")*n(".56")**2
    assert (W-n("4.398"))>0
    show('low linear price',F,G,F1)
    return n(".993")*F,n(".993")*F*G
def rejection():
    # L13.4 at any z>=4.398
    z=Z1
    C2=z*z+25*n(".076")-n(".0323")*(z+n("2.705"))**2
    r=C2.sqrt()
    m,m2=moments(T0)
    old=a*(C2-2*r*m+m2-over(r))
    # movement and atom upper at d=8.22, L<=9.67
    d=n("8.22");L=n("9.67");x=d-z
    mov=a*(x*x-2*x*moments(T1)[0]+m2)
    c=n("6.25")
    growth=V*((c*w).exp()-1-c*w)/w**2
    tail=d**2*L.exp()*(V/2)*(c-w)*phi(c-w)
    small=(d+n(".03"))**2*Q(d-w)
    risk=f(d,L)[0]*(1+growth)+tail+small+n(".000024")
    new=mov+(1+n("1e-7"))*risk+n(".000650")
    show("rejection old and new",old,new)
    assert old>new
def trial():
    d=D+C*rad(H)
    F,g,G=f(D,L0)
    M=hi(F*(abs(C*g+G)*H).exp())
    L=L0+rad(H)
    tangent=p*(p*L/d**2).tan()
    assert L/d**2<n(".5") and n(".5")-(L-tangent)/d**2<n(".41")
    c=n("6.25")
    growth=V*((c*w).exp()-1-c*w)/w**2
    tail=d**2*L.exp()*(V/2)*(c-w)*phi(c-w)
    small=(d+n(".03"))**2*Q(d-w)
    upper=M*(1+n(".41")*growth)+hi(tail)+hi(small)
    # separate remote group
    x=n("5.35")
    assert d+n("6.90")>14 and 14-x>2*one/14
    assert q(T1)*(4*x+8).exp()>1
    old=196*Q(14-x)/q(T1)+(4*x+16)*phi(x)+20*Q(x)
    k=n("1e-7")
    debit=k*(n("2.001")*(25+25*T1*den(T1)/q(T1)).sqrt()+14)**2
    show("trial",F,C*g+G,M,growth,hi(tail),hi(small),old,debit)
    assert old<n(".000024") and debit<n(".000650")
    return (1+k)*(hi(upper)+old)+debit
def over(c):
    s=T0+c
    return ((s**2+25)*q(s)-25*s*den(s))/q(T0)
def corners(bh,k0,k1,U):
    assert bh>n(".02945")
    assert k0-n(".03754")>abs(k1-n(".01485"))*H and U<n(".14517")
    bh=n(".02945");k0=n(".03754");k1=n(".01485");U=n(".14517")
    bl=1/(25+1/n(".47"))
    e1=moments(T1)[0];e2=moments(T0)[1]
    show("corner inputs",bh,bl,k0,k1,e1,e2,U)
    vals=[]
    for z in (Z0,Z1):
        for h in (-H,H):
            X=K+C*h-z; Y=W-z;u=D+C*h-z
            H0=(1-eta)*n(".17")+bh*X**2-a*u**2-U
            H1=2*(a*u-bh*X); H2=bh-a
            L0=k0+k1*h+bl*Y**2-a*u**2-U
            L1=2*(a*u-bl*Y); L2=bl-a
            assert X>0 and Y>0 and H2<L2 and L2<0 and H1>0
            E=H0+H1*e1+H2*e2
            x=n("1.70")
            slope=H1-L1+2*x*(H2-L2)
            assert slope>0
            cross=(L0-H0+x**2*(H2-L2))/slope
            tau=Y-n(".096")/(2*bl)
            assert cross>0 and tau>0
            term=slope*(25*den(T0+cross)-(T0+cross)*q(T0+cross))/q(T0)
            cost=E-bh*over(X)-bl*over(tau)-term-n(".000001")
            show("corner",z,h,cross,E,term,cost)
            assert cost>n(".002")
            vals.append(cost)
    return min(vals)
def pressure():
    L=n("8.659")
    def sig(t):return 1/(1+(-t).exp())
    assert n("8.66")-V/2>L
    pairs=[n(x) for x in ("4.6","5.7","6.8","7.12","7.23","7.28","7.31")]
    for l,t,Y0 in zip(pairs,pairs[1:],("1.14","1.85","2.12","2.18","2.18","2.18")):
        Y=n(Y0)
        assert Y*(l-n(".018"))*sig(L+t*Y-t*t/2)>1
        assert (l+t)/2>5
        F,g,G=f(t,L)
        tails=(2*L+t*t).exp()*Q(2*t-Y)+Q(R(5))
        cost=(l-n(".018"))**2*(F*(1-G)/t**2-tails)
        show("trace",l,t,cost)
        if l<n("5.69"):
            assert cost>1
        else:assert cost>n(".27")
def check():
    inputs()
    print("min",corners(high(),*low(),trial()))
    rejection()
    pressure()
    print('PASS')
if __name__=='__main__':check()
