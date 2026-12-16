"""Independent Gaussian checks for the late continuation. Decimal inputs are exact."""
import os
if not __debug__ or not os.getenv("WITS_SHARED_SLOT_FD"): raise RuntimeError('supervised with assertions only')
from flint import arb as A,ctx
ctx.prec=272
def a(x): return x if isinstance(x,A) else A(str(x))
def row(s): return tuple(map(a,s.split()))
pi=A.pi()
def phi(t):return (-t*t/2).exp()/(2*pi).sqrt()
def Q(t):return (t/A(2).sqrt()).erfc()/2
def q(t):return Q(t/5)
def g(t):return phi(t/5)/5
def show(*arg):print(*[x.str(12) if isinstance(x,A) else x for x in arg])
def sigmoid(t):return 1/(1+(-t).exp())
def J(u,p):
    if u==1:return A(p-1)
    return u**p*u.log()+(1-u**p)*(1-u).log()+(u if p==2 else 0)
def basis(samples):
    z0,z1,z2,z3,z4=samples
    d1=256*z1-81*z0-z4
    d2=16*z2-z0-z4
    d3=256*z3-81*z4-z0
    # d1=108b1+54b2+12b3; d2=4b1+6b2+4b3; d3=12b1+54b2+108b3.
    sm=(d1+d3-18*d2)/48
    dif=(d1-d3)/96
    return z0,(sm+dif)/2,(d2-4*sm)/6,(sm-dif)/2,z4

configs=[
'35.894 31.979 3.75 4.85 .092 0 0 .05',
'44.60852 40.37172 4.15 5 .1115 .25 0 .03',
'43.98 40.52 2.20 4.15 .155 0 .240 .207',
'53.28 49.60 2.20 4.30 .1475 0 .250 .207']
def params(ix):
    m,l,r,R,p,c,de,ep=row(configs[ix])
    slope=g(m+R)/q(m+R)
    B=(q(l)/q(m+R)).log()-a('.001')
    return m,l,r,R,p,c,de,ep,slope,B
def sweep(ix,left,right,xstar,zstar,zmin,zmax,cap=False,tau=a('.2'),v=a('.12'),Y=a('1.6'),n=10):
    m,l,r,R,p,c,de,ep,slope,B=params(ix)
    R=zstar; slope=g(m+R)/q(m+R);B=(q(l)/q(m+R)).log()-a('.001')
    def ell(z):return B+slope*(z-R)
    u0=left-ep
    b=tau/u0
    assert Y*u0*v>1 and v>2*b
    p0=(v/(1-v)).log()
    cut=a('5.4')
    assert (right+de)/2+(p0-ell(r))/(right+de)<cut
    anchors=[]
    for i in range(n+1):
        x,y=(v+(1-v)*(i-1)/n,v+(1-v)*i/n) if i else (A(0),v)
        if i==n:y=A(1)
        h=y-x;w=h*(y+x)
        den=w-2*b*h
        assert den>0 and Y>1
        beta=p0 if not i else (J(y,2)-J(x,2)-2*b*(J(y,1)-J(x,1)))/den
        D=xstar+de
        H=(D/2+(beta-ell(zstar))/D).max(Y+(beta-p0)/D)
        anchors.append((beta,h,w,H))
    def evaluate(s,z,capped):
        D=s+de;u=s-ep
        price=a('.27') if cap else p+a('.04')*(s-c)*(2*z-s-c)
        price+=a('.08')*tau*(s-z)
        raw=-D*(price+u*u*(Q(cut)+tau*phi(cut))+(a('1.075')*tau**2))
        for g0,h,w,hs in anchors:
            W=u*u*w; K=W-2*tau*u*h;F=tau*W
            diff=D*hs-(D*Y+g0-p0 if capped else D*D/2+g0-ell(z))
            raw+=D*(K*Q(hs)+F*phi(hs))+diff*phi(hs)*(K+F*hs)
        return raw
    result=[]
    for z0 in (zmin,zmax):
        for arm in (False,True):
            xx=[left+(right-left)*i/4 for i in range(5)]
            coeff=basis([evaluate(s,z0(s) if callable(z0) else z0,arm) for s in xx])
            scaled = [v/(right+de) for v in coeff]
            assert len(scaled)==5
            assert all(v.is_finite() and v>a('.00488') for v in scaled)
            result.append(min(v.lower() for v in scaled))
    return result

def validate():
    for tau in row('.10 .20'):
        # Use 20+2z on the adverse tail.
        debit=tau**2*(1+tau**2+3*tau**4+15*tau**6/(1-16*tau**2)+Q(A(4)))
        b=1/tau;M=[Q(b),phi(b)]
        for i in range(2,4):M.append((i-1)*M[i-2]+b**(i-1)*phi(b))
        debit+=2*tau*(20*Q(A(4))+2*phi(A(4)))+sum(k*(tau*M[i+1]-M[i]) for i,k in enumerate((400,80,4)))
        show('adverse',tau,debit)
        assert debit<a('1.075')*tau**2
    assert (A(121)-2*a('1e-26').log()).sqrt()<20
    assert q(a('50.98'))-q(a('51.98'))>a('1e-26')
    # measurand likelihood Jensen and report
    for w,V,u,x,r,h,goal in [row('.347 .000817 .0313 7 .000035 .65 .05'),row('.367 .000581 .0241 8 .00000029 .30 .03')]:
        mean=(V*((x*w).exp()-1)/w+r*h*(x*h).exp())*(V/2).exp()
        assert ((x*w).exp()-1)/w>x+u/2
        assert V/2+(1+r).log()<a('.001') and mean<goal
        show('mean',mean)
    for ix in range(4):
        m,l,r,R,p,c,de,ep,slope,B=params(ix)
        if ix<2:Z=a('4.20') if ix==0 else a('4.775')
        else:Z=R
        for ds in ('3.16 4.70 .80','4.70 5.45 1.35'):
            t,T,y=row(ds)
            for z in (Z,R):
                B0=(q(l)/q(m+z)).log()-a('.001')+g(m+z)/q(m+z)*(r-z)
                assert B0>a('9.8')
                assert (1-q(m+r)/q(l)).log()>-a('.001')
            assert p+a('.04')*(R-c)**2<a('1.05')
            for j in (t,T):
                f=(j-a('.207'))*sigmoid(a('9.8')+(j+a('.25'))*(y-(j+a('.25'))/2))
                assert f*y>1 and f*f*Q(y)>a('1.05')
        bound=row('8.70 9.60 8.80 9.10')[ix]
        assert p+a('.04')*(bound-c)*(2*Z-bound-c)<0
    cases=[
       (0,'3.75','4.20','8.70','8.40',False),
       (0,'4.20','4.85','7.87','',False),
       (0,'4.20','4.32','8.10','',False),
       (0,'4.32','4.85','8.10','',True),
       (0,'','4.85','8.31','',True),
       (1,'4.15','4.775','9.60','9.25',False),
       (1,'4.775','5','8.68','',False),
       (2,'2.20','4.15','8.80','8.40',False),
       (3,'2.20','4.30','9.10','8.80',False)]
    for ix,z,Z,end,anchor,cap in cases:
        zz=a(z) if z else lambda t:t-a('3.46')
        Z=a(Z);end=a(end)
        spans=[]
        if anchor or (not cap and end<a('7.9')) or (ix==1):
            spans+=[('5.45','6.6','6.35','.2','.17','1.20'),('6.6','7.60','7.60','.2','.10','1.65')]
            start='7.60'
        else:start='7.87'
        if anchor:
            if ix==1:spans+= [(start,'8.95','8.95','.10','.08','1.7'),('8.95','9.25','9.25','.10','.08','1.7'),('9.25',end,'9.37','.10','.08','1.7')]
            else:spans+= [(start,anchor,anchor,'.10','.08','1.7'),(anchor,end,anchor,'.10','.08','1.71')]
        elif ix==1:spans+=[(start,'8.30','8.30','.20','.10','1.65'),('8.30',end,end,'.20','.10','1.65')]
        else:spans+=[(start,end,end,'.20','.10','1.65')]
        vals=[]
        for xv,xt,xa,tau,v,Y in spans:
            xv,xt,xa,tau,v,Y=map(a,(xv,xt,xa,tau,v,Y))
            if ix<2:assert xt-Y < (a(7) if ix==0 else a(8))
            res=sweep(ix,xv,xt,xa,Z,zz,Z,tau=tau,v=v,Y=Y,cap=cap)
            assert len(res)==4 and all(v>a('.00488') for v in res)
            vals.append(min(res))
        assert all(i>a('.00488') for i in vals)
        show('pressure',ix,z,Z,end,*vals)
validate()

for P,Y,D,t in [row('.155 .092 9.44 1.57'),row('.1475 .1115 9.801 1.38')]:
    X=a('.17')-P
    e=a('.59')
    y=a('.04')*(D-e)+(Y-P-a('.526')*(e*e)/2-X*(a('1.75')*(e*e)-e**4/8))/D
    low=a('.310')+e*(a('3.5')-e*e/2)*X
    show('middle',low,y,low-y)
    omega=A(2).sqrt()*(t-a('1.09'))
    c=(Y-P)/D
    v=P+a('.04')*t*(D-t)+c*t
    D0=a('.04')*(D-2*t)+c
    top=D0*omega.cos()+A(2).sqrt()*(v-a('.31'))*omega.sin()
    l=a('1.09')
    first=a('.46')+l*(a('3.5')-l*l/2)*X
    show('long',first,top,v)
    # .115u²>= .115(2hu-h²)
    h=a('.28')
    A0=a('.1')+X-a('.115')*h*h
    A1=a('.04')*D+(Y-a('.27'))/D
    A2=a('.198')+a('1.4')*X+a('.04')+a('.23')*h
    show('short',4*A0*A2-A1*A1)
    assert low-y>a('.000089') and first-top>a('.024') and 4*A0*A2>A1*A1

# H70 Section 4 is evaluated by H/full_width.py (H72).
assert a('.04')*a('.263')/a('.303')>a('.0344')
assert a('.0344')*a('5.10')**2>a('.092')+a('.04')*a('4.34')**2
assert a('.047')*a('5.10')<a('.24') and a('.047')*a('5.276')<a('.25') and a('.047')*a('4.4')<a('.207')
w,V=row('.69 .00084')
assert a('.000817')+a('.65')**2*a('.000035')<V
J=(4+2*w*w)*V*(V/2+w*w).exp()
s=a('.08')/(a('2.08')-J-a('.00174'))
show('whole fifth',J,s,s*(a('40.756')-a('31.966')))
assert s<a('.03865') and s*(a('40.756')-a('31.966'))<a('.34')
assert a('.03854')*a('.625')<a('.0241')
assert a('8.070')-a('.24')-a('.0313')>a('7.07')
assert a('7.87')-a('.65')>a('7.07')
for S,X,h,V,M3,M4 in [row('.03865 31.966 .0313 .000981 .000094 .000009'),row('.03854 40.09 .0241 .000581 .000045 .0000031')]:
    K=25*S/X
    show('centered',K,K**2,3*K**3,9*K**4)
    assert K<h and K*K<V and 3*K**3<M3 and 9*K**4<M4
print('PASS. Original posterior, both wings separately, no assumptions on a final cut.')
