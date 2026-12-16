"""Directed scalar certificates for Result.tex. Requires python-flint. No solver."""
from flint import arb as A,ctx
from math import comb
if not __debug__: raise RuntimeError('assertions required')
ctx.prec=240
def a(t):
    return t if isinstance(t,A) else A(str(t))
def row(s): return tuple(a(t) for t in s.split())
def show(*r): print(*(x.str(11) if isinstance(x,A) else x for x in r))
pi=A.pi()
def phi(x): return (-x*x/2).exp()/(2*pi).sqrt()
def Q(x): return (x/A(2).sqrt()).erfc()/2
def q(x): return Q(x/5)
def mean(x): return 5*phi(x/5)/q(x)-x
def binrisk(d,L):
    # H69 §1. Distance from the crossing on each half line.
    n=26
    s=[A(0),A(0),A(0)]
    for sign in [-1,1]:
        half=[A(0)]*3
        for j in range(n):
            w=A((-1)**j*sum(comb(i,j)*(1<<(n-i-1)) for i in range(j,n)))/(1<<n)
            y=d/2+sign*L/d+j*d
            I=Q(y)/phi(y)
            for i,t in enumerate([I,1-y*I,I-y*(1-y*I)]): half[i]+=w*t
        for i,t in enumerate(half): s[i]+=sign**i*t*A(1).union(A(1)/(1-A(2)**-n))
    f=d*d*phi(d/2-L/d)*s[0]
    m=L/d+s[1]/s[0]
    v=(L/d)**2+2*L/d*s[1]/s[0]+s[2]/s[0]
    return f,1/d-d/4+v/d,a('.5')-m/d
def occupation():
    u,U,l,T,z0,z1=row('35.894 35.906023 31.966 31.979 4.19997 4.85')
    lo,hi=row('40.09 40.76')
    def od(t,x):return (q(t)/q(x)-1).log()
    L,h,c,zz,tau,eps=row('12.47 .56 .19 4.525 .61 .023')
    assert lo<u+z0 and U+z1<hi and L-h<od(T,u+z0) and od(l,U+z1)<L+h
    p,W,eta,d,s,r,tmin=row('.155 9.439 .70 8.73 8.56 1.11 7.86')
    assert L-h>a('11.85') and L+h-eta.log()<a('13.7')
    hz=(hi/25+1/lo)/(1-q(lo)/q(T))
    assert 1-tau*lo/25<a('.022') and tau*hz-1<a('.022')
    for t,v in [(T,u),(l,U)]:
        assert abs(tau*(od(t,v+zz)-L))<a('.0143')
    assert a('.0143')+a('.326')*a('.022')<eps
    dm=d-c*h; dp=d+c*h
    V,M3,M4,w,neg,F=row('.000981 .000094 .000009 .34 .0313 6.50')
    assert dp/2+(L+h+4)/dm<F
    delta=V*F**2/2+M3*F**3/6+M4*((F*w).exp()-1-F*w-(F*w)**2/2-(F*w)**3/6)/w**4
    D=dm+a('7.80'); C=1/q(hi); y=D/2-C.log()/D
    assert y>3 and D-y>3
    rem=D**2*C*Q(D-y)+((D-2*y)**2+4)*Q(y)+4*(D-y)*phi(y)+(dp+neg)**2*Q(dm-w)
    f,fd,fl=binrisk(d,L)
    trial=(1+delta/2)*f*(h*abs(c*fd+fl)).exp()+rem
    show("moment allowance, remote and small observations, constant refit",delta,rem,trial)
    assert trial<a('.15661')
    t0=tmin-2*c*h
    chi=a('.25')+1/t0**2+3*(a('13.7')**2+pi*pi)/t0**4
    H=1/(r*r+2*r*(s+c*h-t0)/3)-chi/2
    g=a('.23829')
    assert H>0 and s-c*h>tmin
    fw,_,fwL=binrisk(W,L)
    for b in (-h,h):
        f,fd,_=binrisk(s+c*b,L+b-eta.log())
        lower=f*(-(fd+2/r)**2/(4*H)).exp()
        show("minorant at log offset",b,lower)
        assert lower>g
        assert fw*(1+fwL*b)>a('.0378')+a('.014')*b
    flarge=binrisk(W,L+h)[0]
    assert flarge<a('.052') and (W/4-1/W)*flarge<a('.106')
    assert a('.5')-(L+h)/W**2>1/W
    c0=W/4-1/W-((L+h)**2+pi*pi)/W**3
    assert c0>0 and c0**2>a('.25')+1/W**2+3*((L+h)**2+pi*pi)/W**4
    alpha=1/(25+r*r/(eta*g)); B=1/(25+1/a('.46'))
    assert alpha<B<a('.04') and B*tau*tau-a('.04')*(tau-c)**2<a('.007')
    show("two quadratic coefficients",alpha,B)
    def ex(t,i=1):
        assert t>0
        return q(lo+t)/q(lo)*(mean(lo+t) if i==1 else 25-(lo+t)*mean(lo+t))
    for b in (-h,h):
        for v in (-eps,eps):
            z=zz+tau*b+v
            k=s+c*b+r; d1=d+c*b
            A0=a('.0378')+a('.014')*b-a('.007')*b*b
            y=a('1.5')
            val=(1-eta)*p+alpha*(k-z-y)**2-A0-B*(W-z-y)**2
            slope=2*(B*(W-z-y)-alpha*(k-z-y))
            hinge=y-val/slope
            K=(1-eta)*p+alpha*(k-z)**2-a('.04')*(d1-z)**2-a('.15661')
            lin=a('.08')*(d1-z)-2*alpha*(k-z)
            assert slope>0 and lin>0
            low=K+lin*mean(hi)-(a('.04')-alpha)*(25-lo*mean(lo))
            low-=slope*ex(hinge)+alpha*ex(k-z,2)+B*ex(W-z-a('.106')/(2*B),2)
            show("log offset, shift error, integrated saving",b,v,low)
            assert low>a('.00148')
if __import__('os').environ.get('SIGNALING_EXTENDED')=='1': occupation()

def slope_test(B,W,separate,r,L,c,k,b):
    B,W,separate,r,L,c,k,b=map(a,(B,W,separate,r,L,c,k,b))
    V=(a('.625')*B)**2
    x=w=W
    u=r*(w+a('.607'))*(w*w/2).exp()
    v=r*(w+a('1.607'))*(((1+x)**2+V)/2).exp()
    tail=4*(1+1/(L*L-1))*Q(L)+w*(4+w*L)*phi(L)
    jk=(4+2*w*w)*a('.625')**2*(V/2+w*x).exp()
    aux=sum(y*L**(i+1)*(1/A(i+1)+((L*x).exp()-1)/(i+2))
            for i,y in enumerate([2,5*w,4+2*w*w,2*w]))
    extra=(4+2*w+v)*(w+a('1.607'))*x.exp()
    C=2*w*u+u*u/2+tail+r*phi(A(0))*((x*x+V)/2).exp()*(aux+extra)
    def guard(t):return a('2.08')-separate-c-k*t*t-a('.08')/t
    show('slope, C, coefficient, two margins',b,C,jk,guard(b),guard(B))
    assert C<c and jk<k and guard(b)>0 and guard(B)>0

def pressure():
    # Prefix means, odds and gain at the fifth departure.
    V,w,r,e=row('.000817 .347 .000035 .65')
    assert (V*((7*w).exp()-1)/w+r*e*(7*e).exp())*(V/2).exp()<a('.027')
    assert V/2+(1+r).log()<a('.001')
    assert 4850-4400-37==413
    H=a('3.915')+a('4.85')
    assert a('.08')*a('.0177')*((H*H-a('.413')**2)/2-a('.749')*H)>a('.0449')
    assert a('.08')*a('.0177')*(H-a('.749'))<a('.0115')
    X=a('35.894')+a('4.85')
    assert (q(a('31.979'))/q(X)).log()-a('.001')>a('12.98')
    assert X/25+1/X<a('1.66')
    assert (q(a('31.979'))/q(a('40.094'))).log()-a('.001')>a('11.91')
    # Prefix for the subsequent length test.
    x,y,Y=row('40.52 46.18 48.13')
    assert (q(x)/q(Y)-1).log()>a('13.65') and (q(x)/q(y)-1).log()>a('9.8')
    assert (Y/25+1/y)/(1-q(y)/q(x))<a('1.95')
    assert a('.047')*a('5.10')<a('.24') and a('.047')*a('4.40')<a('.207')
    assert a('.78')*a('.44')*a('2.953')>1
    beta=a('.56')-a('.56').log()
    assert beta<a('1.14') and a('.78')+(a('1.14')-(a('.44')/a('.56')).log())/a('3.16')<a('1.22')
    assert a('7.78')/2-((a('.56')/a('.44')).log()+a('12.98'))/a('7.78')>a('2.19')
    assert a('3.13')**2*Q(a('3.16'))<a('.008') and a('8.8')**2*Q(a('5.4'))<a('.00001')
    assert a('2.953')**2*Q(a('1.22'))-a('.008')>a('.155')+a('.04')*a('4.15')**2
    assert a('3.13')**2*Q(a('1.22'))-a('.008')>a('.092')+a('.04')*a('4.85')**2
    def tangent(x,A0,c,density=False):
        ac=phi(x)*(x if density else 1)
        aa=(phi(x) if density else Q(x))+ac*x
        assert ac<c and aa>A0 and x>1
    def upper(t,z,six):
        return (a('.155') if six else a('.092')-a('.0449')+a('.0115')*(a('4.85')-z))+a('.04')*t*(2*z-t)
    for i in (0,1):
        E=a('.207') if i else a('.03')
        D=a('.24') if i else a('0')
        split=a('7.90') if i else a('7.5')
        end=a('8.80') if i else a('8.70')
        assert upper(end,a('4.15') if i else a('4.20'),i)<0
        for last in [False,True]:
            z=a('4.15') if i else a('4.20') if last else a('4.85')
            B=a('13.65') if i else a('12.98')-a('1.66')*(a('4.85')-z)
            H0,A0,c,eps=row('2.78 .0259856 .0083697 .00001' if last else '2.37 .06590 .02406 .008')
            tangent(H0,A0,c)
            assert (a('.08')-a('1.95')*c)*a('3.16')>a('.0115')
            def gap(t):
                arg=(t+D)/2-(B-a('1.14'))/(t+D)
                return (t-E)**2*(A0-c*arg)-eps-upper(t,z,i)
            left,right=(split,end) if last else (a('3.16'),split)
            show('unsigned',i,left,right,gap(left),gap(right))
            assert gap(left)>a('.0015') and gap(right)>a('.0015')
            assert upper(E,z,i)+eps>0 and z>E  # constant and linear coefficients
    tau=a('.2'); lo=a('7.5'); hi=a('7.87'); B=a('12.98')
    low=lo/2-(B+A(9).log())/lo
    assert low>a('1.72') and low*(lo-a('.03'))*a('.1')>1
    ln=a('.9').log()
    assert a('.9')-ln<a('1.006') and a('.9')/(1-a('.4')/(lo-a('.03')))-ln<a('1.06')
    # H70 §1 signed debit, adverse side. At least 10^(-26) mass within 11.
    assert q(a('31.979'))-q(a('32.979'))>a('1e-26') and (A(121)-2*a('1e-26').log()).sqrt()<20
    debit=tau**2*(1+tau**2+3*tau**4+15*tau**6/(1-16*tau**2)+Q(A(4)))
    y=1/tau;M=[Q(y),phi(y)]
    for i in range(2,4): M.append((i-1)*M[i-2]+y**(i-1)*phi(y))
    debit+=2*tau*(20*Q(A(4))+2*phi(A(4)))+sum(c*(tau*M[i+1]-M[i]) for i,c in enumerate((400,80,4)))
    assert debit<tau**2*a('1.075')
    assert tau**2*a('1.075')+hi**2*(Q(a('5.4'))+tau*phi(a('5.4')))<a('.04301')
    A1,c1,A2,c2=row('.059356 .021321 .147949 .052319')
    def H(t,b):return t/2-(B-b)/t
    tangent(H(hi,a('1.06')),A1,c1)
    tangent(H(hi,a('1.006')),A2,c2,True)
    assert (a('.08')-a('1.66')*(c1+tau*c2))*lo>a('.016')+a('.0115')
    z=a('4.85'); E=a('.03')
    def signed(t):
        u=t-E
        return (u*u-a('.4')*u)*(A1-c1*H(t,a('1.06')))+tau*u*u*(A2-c2*H(t,a('1.006')))-a('.04301')-a('.016')*(t-z)-upper(t,z,0)
    show('signed',debit,signed(lo),signed(hi))
    assert signed(lo)>a('.30') and signed(hi)>a('.004')
    assert a('.04301')+a('.016')*(E-z)+upper(E,z,0)>0
    assert A1-c1*H(E,a('1.06'))>0
    # Completed group 5.
    p=a('.03865'); V=a('.00084'); W=a('.69')
    assert a('.000817')+a('.000035')*a('.65')**2<V
    assert a('.08')/(a('2.08')-a('.00174')-(4+2*W*W)*V*(V/2+W*W).exp())<p
    span=a('40.756')-a('31.966')
    assert p*span<a('.34')
    assert a('.04')*a('4.20')**2+a('.087')-a('.04')*p*span**2>a('.155')+a('.04')*a('3.59')**2
    assert a('.08')/(a('.08')+A(46)/45-a('.81'))<a('.274')
    assert a('35.894')+hi>a('43.76')
    def odds(m,c,h):return q(m+h)/(q(m-c)-q(m+h))
    assert odds(*row('43.76 3.59 2.20'))<a('.000049')
    assert 25/a('40.09')<a('.625')
    slope_test(*row('.274 1.18 .00087 .000049 3.25 .28 11 .047'))
    # A single unsigned estimate on the attached entering trace.
    assert hi/2-(a('11.91')+A(4).log())/hi>a('2.24')
    assert a('.8')-a('.8').log()<a('1.024')
    t=a('8.10')
    lower=(t-a('.03'))**2*(Q(t/2-(a('11.91')-a('1.024'))/t)-Q(a('5.4')))
    coarse=(hi-a('.03'))**2*Q(t/2-(a('11.91')-a('1.024'))/t)-t*t*Q(a('5.4'))
    upper=a('.155')+a('.04')*a('.047')*a('5.10')**2
    show('entering risk upper, lower, coarser lower',upper,lower,coarse)
    assert lower>a('.220') and coarse>a('.209')>upper
    assert a('35.894')+t>a('43.98')
    assert odds(*row('43.98 3.46 4.15'))<a('.00000140')
    assert a('9.50')*a('.047')<a('.447')
    slope_test(*row('.047 .447 .00001 .0000014 4.30 .00090 2.11 .03854'))
    assert a('9.50')*a('.03854')<a('.367')
pressure()

def stationarity_and_handoff():
    # H69 departure at v+4.85, with the same wider input box used there.
    ell,v0,v1,z,d,w,h,V,r,j,L,y=row('31.964 35.89 35.91 4.85 8.90 .347 .0313 .000817 .000035 7.80 6.5 .65')
    X=v0+z; Y=v1+z; B=(q(ell)/q(Y)).log()
    f,_,G=binrisk(d,B)
    assert d/2+(B+4)/d<L
    delta=V*((L*w).exp()-1-L*w)/w**2+r*(L*y).exp()
    near=f*(1+delta*G)+(d+h)**2*Q(d-y)
    J=d+j;C=1/q(Y); cut=J/2-C.log()/J
    assert cut>3 and J-cut>3
    far=C*J*J*Q(J-cut)+((J-2*cut)**2+4)*Q(cut)+4*(J-cut)*phi(cut)
    new=near+far+a('.04')*((d-z)**2-2*(d-z)*mean(Y)+25-X*mean(X))
    H=a('.04')*(z*z-a('.03866')*(Y-ell)**2)+a('.087')-a('.08')*y*(z-a('4.4')-a('.034'))
    old=(H.sqrt()-a('.2')*mean(X))**2
    assert H>a('.8866') and old-new>a('.0464')
    show('H69 departure price, saving',H,old-new)
    # I62 and H70 attachment, for group 6 only.
    p,Y,D,t,h,l=row('.155 .092 9.44 1.57 .59 1.09')
    x=a('.17')-p; k=a('.28')
    A0=a('.1')+x-a('.115')*k*k
    A1=a('.04')*D+(Y-a('.27'))/D
    A2=a('.198')+a('1.4')*x+a('.04')+a('.23')*k
    assert A0>0 and 4*A0*A2>A1*A1
    upper=a('.04')*(D-h)+(Y-p-a('.09'))/D
    lower=a('.310')+h*(a('3.5')-h*h/2)*x
    assert upper<a('.33943')<lower
    assert a('.526')*h*h/2>a('.09')
    omega=A(2).sqrt()*(t-l)
    det=(Y-p)/D
    def bound(t):return p+a('.04')*t*(D-t)+det*t
    top=(a('.04')*(D-2*t)+det)*omega.cos()+A(2).sqrt()*(bound(t)-a('.31'))*omega.sin()
    low=a('.46')+l*(a('3.5')-l*l/2)*x
    assert bound(l)>a('.35') and a('.04')*(D-l)+Y/(D-t)<a('.37')
    assert low-top>a('.024')
    assert a('.04')*a('.263')/a('.303')>a('.0344')
    assert a('.0344')*a('5.10')**2>a('.092')+a('.04')*a('4.34')**2
    show('I62 gaps, middle and long',lower-upper,low-top)
    # Final entropy upper and both conditional moments.
    b=a('3.30'); Z=(a('.37')**2-2*a('1e-17').log()).sqrt()
    M=[Q(b),phi(b)]
    for j in range(2,5):M.append((j-1)*M[j-2]+b**(j-1)*phi(b))
    e=p+a('.04')*a('.03854')*a('5.10')**2
    top=2+(b*b-1)*e+2*sum(y*(M[i+2]-b*b*M[i]) for i,y in enumerate([Z**2,4*Z,4]))
    show('curvature upper and sixth slope lower',top,a('.08')/(a('.08')+top))
    assert q(a('40.76'))-q(a('48.13'))>a('1e-17')
    assert top<a('4.422') and a('.08')/(a('.08')+top)>a('.0176')
    for slope,x,u,V,V3,V4 in [row('.03865 31.966 .0313 .000981 .000094 .000009'),row('.03854 40.09 .0241 .000581 .000045 .0000031')]:
        b=25*slope/x
        assert b<u and b*b<V and 3*b**3<V3 and 9*b**4<V4
    lower=a('44.5947')-a('.0241')
    P=lower+a('.0176')*(lower-a('40.386'))+a('4.15')
    assert P>a('48.79424') and q(a('48.79424'))/(q(a('40.386'))-q(a('48.79424')))<a('2.56e-7')
    show('measurement lower from imported I70 corners',P)
stationarity_and_handoff()
print('PASS. Scalar tests through the measured sixth group, conditional on the stated analytic and upstream inputs.')
