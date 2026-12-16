"""Ordinary measured fifth branch. L17 formula implemented with scalar checks only."""
from center32 import *
def moments3(l,r,m):
    a=Q(l-m)-Q(r-m)
    b=m*a+phi(l-m)-phi(r-m)
    c=m*b+a+l*phi(l-m)-r*phi(r-m)
    d=m*c+2*b+l*l*phi(l-m)-r*r*phi(r-m)
    return a,b,c,d
def loss(r,w,x,v,delta):
    # L17 Gaussian truncation and logarithmic tangent
    L=R("2.55")-R(".75")*x+R(".35")*(R(".006667")/r).log()+R(".08")*delta
    assert L>1
    B=r*(w*w/2).exp()*(w+R(".607"))
    neg=w*B+delta*(B*B+2*w*B)/2
    M=r*(((1+x)**2+v)/2).exp()*(1+w+R(".607"))
    tail=4*(1+delta/(L*L-delta))*Q(L)+4*w*phi(L)+w*w*(L*phi(L)+(1-delta)*Q(L))
    def upper(l,h,u):
        low=R(0);high=L+1
        for _ in range(10):
            t=(low+high)/2
            a,b,c,d=moments3(l,h,t+x)
            I=u*(c-delta*a)+4*b; J=u*(d-delta*b)+4*c
            assert I>0
            y=(t-J/I)*(w+t)
            if y>1: high=t
            else: low=t
        # global tangent maximum at the final t, irrespective of the search
        assert y>0
        return r*(v/2+x*x+t*x+y-1).exp()*(t+w)*I/y
    ret=upper(R(delta),L,2*w)
    if delta:ret+=upper(R(0),R(1),-2*w-M)
    return ret+neg+tail
def ell(h):
    m=n("35.06")
    return (q(m-n("2.91"))/q(m+h)-1).log()
def narrow(K,w,z0,t):
    K=n(K);w=n(w);z0=n(z0);t=n(t)
    d=n("1.8")
    def P(z):return (K-2*w)*(z*z-1)-z**3-z
    def Y(z):return K/(1+(K*(d-z)).exp())
    assert Y(d)>w+2*d/(d*d-1)
    assert n("2.4")**2*Q(n("1.5"))>n(".27")
    assert K>n("2.4")+w
    assert (Y(d)-w)**2*(Q(d)-Q(R(2)))+(Y(R(2))-w)**2*Q(R(2))>n(".27")
    assert 2*w+n(".1")<n(".30")*K and K>5
    assert z0**3+z0<n("1.3")*K
    m=K*K*n("1.3")   # P >= -1.3 K and Y <= K exp(K(z-d))
    b=phi(R(0))*Y(R(0))+m*(K*(K/2-d)).exp()*(Q(K-z0)-Q(K))
    pos=Y(n("1.7"))*P(n("1.7")).min(P(n("2.8")))*(Q(n("1.7"))-Q(n("2.8")))
    assert b<n(".148") and b<pos and P(t)>0 and P(z0)>0
    assert 2*(K-2*w)*t-3*t*t-1<0 and 3*t>K-2*w
    tail=K*phi(t)*(t*t+3-(K-2*w)*t+P(t)/t)
    u=K*(-K*d).exp()
    neg=phi(R(0))*(u*u/2+2*w*u)/K+w*u*(-2*K/w).exp()
    show("logistic half",K,w,b,pos,tail,neg)
    return tail+neg
def slope():
    r=(-ell(n("4.4"))).exp()
    u=q(n("35.06"))/(q(n("32.15"))-q(n("39.46")))
    T=n("25")/n("35.06")
    v0=moments(n("31.66"));sig2=v0[1]-v0[0]**2
    show('ratios',r,u,sig2)
    assert r<n(".000024") and u<n(".019") and sig2<n(".546")
    assert n("4.91")-n("1.18")**2/(4*n("4.91"))>n("4.25")
    assert n("7.07")-n(".46")**2/(4*n("7.07"))>n("6.9")
    assert n("6.1")-n(".4")-n(".46")**2/(4*n("5.7"))>n("5.6")
    for free in [False,True]:
        L=n(".135");A=B=n(".59")
        for j in range(4):
            w=A+B
            V=A**2/4+u*(A*L*T+2*(L*T)**2) if j==0 else sig2*L**2
            delta=int(j>1)
            assert w<=n("1.181")
            if delta:assert w<n(".46")
            if j==2:assert B<n(".25") and L<n(".055")
            if j==2:
                if not free:
                    assert L<n(".047")
                    refined()
                    out=narrow("5.6",".46","1.4","4.1")
                    assert out<n(".00045")
                inn=narrow("6.9",".46","1.3","5.60")
                assert inn<n(".00001")
            def speed(x):
                if delta:
                    curv=2-(4+2*w**2)*V*(V/2+w*x).exp()-n(".00001")
                    if not free:curv-=n(".00045")
                else:
                    curv=2-n(".271")-(n("4.31")*V*(V/2+w*x).exp()).min(w**2-w**4/8)
                if free:curv-=loss(r,w,x,V,delta)
                assert curv>0
                return n(".08")/(n(".08")+curv)
            incoming=speed((A+u*L*T).min(w))
            outgoing=speed(w)
            show("free" if free else "gap",n(j),w,V,incoming,outgoing)
            A=(n("4.75")*incoming).min(n(".59")).upper();B=(n("4.4")*outgoing).min(n(".59")).upper();L=(incoming.max(outgoing)).upper()
        assert L<n(".03866") and A+B<n(".354") and sig2*L**2<n(".000981")
    pressure2()
    assert n(".03866")*25/n("31.66")<n(".0313")
    assert n(".17")+n(".04")*n(".03866")*n("4.75")**2<n(".205")
    assert q(n("32.52"))-q(n("38.81"))>n("1e-11")
    assert n(".354")**2-2*n("1e-11").log()<n("7.25")**2
    t=n("3.3");m=[Q(t),phi(t)]
    for i in range(2,5):m.append(t**(i-1)*phi(t)+(i-1)*m[i-2])
    upper=2+sum(2*x*(m[i+2]-t*t*m[i]) for i,x in enumerate([n("7.25")**2,29,4]))+n(".205")*(t*t-1)
    show("upper curvature and slope lower",upper,n(".08")/(n(".08")+upper))
    assert upper<n('4.429') and n(".08")/(n(".08")+upper)>n(".0177")
def check_trace(l,r,h,H,cut,Lmax="12",w=".393",v=".59"):
    l=n(l);r=n(r);h=n(h);H=n(H);cut=n(cut);w=n(w);v=n(v)
    assert h<l/2-n("2.125")/l or (h>3 and h<H)
    L=ell(h).min(n(Lmax));d=r+w;m=l-v
    assert r>l and h<H and d>m>0
    ytop=l-n(".1")
    assert 2*ytop<=m+d and ytop>cut and ytop<l and d**2/2>L
    gap=cut*m/(1+(d*d/2-d*cut-L).exp())
    F,g,G=f(d,L)
    toll=(2*L+d*d).exp()*Q(2*d-cut)+Q(ytop)
    cost=m*m*(F*(1-G)/d**2-toll)
    y=l.max(H).min(r)
    U=n(".17")+a*y*(2*H-y)
    show("trace",l,r,h,H,L,cut,gap,cost,U,cost-U)
    assert gap>1 and cost>U
def preliminary():
    check_trace("3.16","4",".8","3.2",".95")
    v=n(".65")
    d=n("4.393")
    minimum=n("2.57")/(1+(d*d/2-d*v-ell(n("3.2"))).exp())
    assert minimum*v>1 and minimum**2*(Q(v)-Q(R(3)))>n(".17")+a*n("4.4")**2
    for x,y,h,u,v in [("4","4.5","1.4","1.03",".63"),("4.5","5","1.7","1.25",".91"),("5","5.5","2.07","1.47","1.22")]:
        check_trace(x,y,h,"3.2",u)
        check_trace(x,y,"3.2","4.4",v)
    assert n("2.91")*n(".135")<n(".393")
def refined():
    assert n(".047")*n("2.91")<n(".137") and n(".047")*n("4.4")<n(".207")
    check_trace("5.5","6.1","2.3","3.2","1.66","12",".137",".207")
    check_trace("5.5","6.1","3.2","4.4","1.47","12",".137",".207")
def pressure2():
    assert n("2.91")*n(".03866")<n(".113") and n("4.4")*n(".03866")<n(".171")
    assert n("8.04")/2-n("2.125")/n("8.04")>n("3.75")
    assert n("6.1")/2-n("2.125")/n("6.1")>n("2.70")
    assert ell(n("3.75"))>n("9.63")
    assert den(n("38.81"))/q(n("38.81"))/(1-q(n("37.76"))/q(n("32.15")))<n("1.59")
    L=n("9.63");B=L-n("1.59")*n("1.05")
    assert B>n("7.94")
    l=n("6.1");t=n("8.04");D=l+n(".113");D1=t+n(".113")
    alpha=n("1.8")
    Y=D/2-(L+alpha)/D
    V=(l-n(".171"))*Y/(1+alpha.exp())
    toll=(t-n(".171"))**2*((-2*alpha).exp()*phi(Y)/(3*D/2+(B+alpha)/D1)+Q(n('5.5')))
    mult=(1-n(".284")/D)**2*(n(".5")+(B-p*(p*L/D**2).tan())/D1**2)
    show("band",Y,V,toll,mult)
    assert D-n(".142")>n("5.5") and V>n("1.06") and toll<n(".029") and mult>n(".52")
    assert n(".8")*(n(".17")+a*l*(n("7.5")-l)+n(".029"))<n(".08")*l
    assert D*D/16-n(".75")-(n(".5")+1/D**2)*(L**2+p*p)/D**2>0
    d=n("7.55");F,g,G=f(d+n(".113"),L);v=n(".52")*F
    S=v*g+n(".08")*(d-n("3.75"));margin=v-(n(".17")+a*d*(n("7.5")-d))-S**2/n(".16")
    show("tangent",d,v,S,margin)
    assert margin>n(".03231")
    assert (-ell(n("3.75"))).exp()<n(".00007")
def entry():
    assert n(".09")/n("8.79")>a*n(".19")
    assert n(".14")*(1-n("1.18").cos())/n(".59")**2>n(".248")
    assert 1/(25+1/n(".248"))>n(".0344")
    assert n(".19")/n("8.79")-a*n(".19")>n(".1")/n("8.60")
    assert n(".176")/n("8.79")-a*n(".19")>n(".086")/n("8.60")
    assert n(".0344")*n("4.75")**2>n(".08")+a*(n("8.79")-n("4.75"))**2
    assert n("7.31")-n("4.398")>n("2.91")
    assert n("27.75")+n("7.31")>n("35.0599")
    assert n("27.90")+n("8.79")<n("36.89")
    assert n("7.31")-n(".24")>n("7.0699")
    pressure()

if __name__=='__main__':
    entry()
    preliminary()
    # The two broad passes within slope() now precede refined() even in execution.
    slope()
    print("PASS corrected narrow integrals, both endpoint alternatives")
