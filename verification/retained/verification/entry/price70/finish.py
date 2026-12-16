"""Interpolation certificate. Run the nodes first, redirect to samples.log."""
from certificate import *

def analytic(n):
    N,rho,q,g=params(n)
    t=trial(n)
    limit=list(map(r,['42','2.1','37','2.1','8.5','.15','.14','.002','-6.5','.8','.8','1.35','13','8.2','.15','-6.5']))
    for x,y in zip(geometry(t,rho,20),limit):assert x<y,(x,y)
    for row in t.T:
        assert sum(5**j*mag(p(pm(t.length))) for j,p in enumerate(row) if j)<3
    # One sector bound for observation strip and phase ellipse.
    W=(r('6.5')**2-2*r('6.5')*r('.14')-r('.302')**2)/2-13
    assert W>7
    eps=2/(R(7).exp()-1)
    assert r('.3')*r('4.24')<r('1.35')
    assert (1-eps)*r('1.35').cos()-eps>r('.2')
    assert r('.8').cos()>r('.6') and r('6.5')-r('.28')>6
    assert (37**2+r('2.1')**2)<40**2 and (42**2+r('2.1')**2)<43**2
    assert r('8.5')+r('.15')<9 and 11*9*gamma(Z)*(r('2.1')**2/50).exp()<9
    assert gamma(Z)*(r('2.1')**2/50).exp() <6*a
    C=r('1.01')*(r('4.2')**2/2).exp()
    assert 1+(r('.15')/r('6.5'))**2<r('1.01')**2 and C<7000
    # complex kernel, movement, integral of partial source derivative
    assert C*240**2+a*83**2+2*a*9*83<r('5e8')
    assert C*(2*240+r('5.2')*240**2)+2*a*83<r('3e9')
    assert 9*r('5e8')<r('1e21') and 9*r('3e9')**2<r('1e21') and 10*(2*r('5e8')/r('.6'))**2<r('1e21')
    # Real source error.
    assert gamma(Z)*(R(11)**2/50).exp()<1
    assert 42+r('4.5')*r('2.6')<54 and r('4.5')*r('2.4')<11
    assert r('4.5')*(77**2*r('4.5').exp()+a*94**2+2*a*25*94)<r('4e6')
    assert r('4.5')*((154+4*77**2)*r('4.5').exp()+2*a*94)**2<r('5e13')
    delta=n*8*r('4e6')/(4*5**(2*q-1))
    delta2=delta*r('5e13')/r('4e6')
    assert 6*gamma(R(42))>r('1e-16')+delta
    assert (R(43)/25).exp()/(6*a)<25
    assert 80**2+a*80**2+2*a*9*80+1<10000
    # Real lattice error, omitted likelihoods and the contour truncation
    assert r('.045').exp()*(480+r('1.3')*240**2)<r('1e5')
    strip=2*r('1e5')/((2*pi*r('.30')*g).exp()-1)
    def tail(L):
        return 2*((80**2+160)*Q(L)+80**2*phi(L))
    assert 17-r('1.18')>r('15.7')+I/g and g>=30
    assert 15-r('.14')>r('14.8')
    omitted=120*80*(2+160*95)*2*phi(r('15.82'))/r('1e-21')
    assert r('1.18')>r('1.01')+r('.14') and 55+37<95
    omega=strip+tail(r('15.7'))+omitted
    clip=tail(r('14.8'))
    assert delta<1 and r('2e-12')**r('.5')<r('1.5e-6')
    dJ=delta+2*omega+clip
    dF=162*(2*delta).sqrt()+delta2.sqrt()+2*omega+clip
    dR=320*(50*delta).sqrt()+2*R(10).sqrt()*(r('1e20')*delta+omega+clip)
    assert dF<r('1e-7') and dR<r('1e-7')
    # Analytic squares interpolated on nodes. The residual norms computed
    # at each node are <1.5e-6. Increase the multiplier to 4e-6.
    alias=4*r('1e21')/((rho-1)*rho**(N-1))
    leb=R(2*N).sqrt()
    dj=alias+leb*dJ+clip
    df=alias+leb*r('4e-6')*dF+r('1e6')*clip
    dr=alias+leb*r('4e-6')*dR+r('1e6')*clip
    show('source cost, squared derivative, strip, mask, clip',delta,delta2,strip,omitted,clip)
    show('alias, value, squared force, squared rank',alias,dj,df,dr)
    return t,(dj,df,dr)

def samples(n):
    N=params(n)[0];nodes=[]
    text=(root/'samples.log').read_text().splitlines()
    ident=''.join(u+'\n' for u in text if u.startswith('sample '))
    assert hashlib.sha256(ident.encode()).hexdigest()=='e8cb4a884ec4509af3d2e04247df506a03fb5fb00c60ae6353dc9030c5398986'
    assert 'PASS real samples '+str(n) in text
    for line in text:
        if not line.startswith('sample '+str(n)+' '):continue
        _,_,k,*v=line.split()
        assert int(k)==len(nodes) and len(v)==3
        u=list(map(R,v))
        assert abs(u[1])<r('2e-12') and abs(u[2])<r('2e-12')
        nodes.append(u)
    assert len(nodes)==N//2
    return nodes

def interpolants(vals,err,d=23):
    m=len(vals)
    coeff=[]
    for j in range(m):
        w=[(1 if j==0 else 2)*((2*k+1)*pi*j/(2*m)).cos()/m for k in range(m)]
        coeff.append(tuple(dot(v,w) for v in zip(*vals)))
    X=P([-1,2]); U=basis(d,X,True)
    ret=[]
    for c,e in zip(zip(*coeff),err):
        pol=dot(U,c[:d+1])
        rem=total(c[d+1:])
        ret.append((pol,e+rem))
        show('truncation, intercept',rem,pol[0],n=26)
    return ret
def bernstein(tag,f,l=Z,h=I,d=52):
    assert f.degree()<=d and h>l
    p=Z
    for coeff in reversed(f.coeffs()):
        p=p*P([l,h-l])+coeff
    v=min(sum((p[j]*comb(i,j)/comb(d,j) for j in range(i+1)),Z).lower() for i in range(d+1))
    show(tag,v,n=18)
    assert v>0,tag
def prove(n):
    t,err=analytic(n)
    vals=samples(n)
    (J,dj),(F2,df),(R2,dr)=interpolants(vals,err)
    J-=dj;F2+=df;R2+=dr
    b2=P([0,t.length**2])
    if n==9:
        den=1+r('.08')*b2+r('.009')*b2**2
        diff=J-r('.16692231009555')+r('2.19e-10')
        bernstein('nine trial',diff*den-r('1.08e-7')*b2)
        for a0,b0,f in [(r('.055')**2/t.length**2,I/t.length**2,b2),(I/t.length**2,I,P([1]))]:
            bernstein('nine force',r('6.1e-7')**2*f-F2,a0,b0)
            bernstein('nine rank',r('3.8e-7')**2*f-R2,a0,b0)
            bernstein('nine combined charge',r('1.2e-10')*f-302*F2-25*R2,a0,b0)
    else:
        bernstein('central trial',J-r('.16692231009554017388')-r('1.08493e-7')*b2)
        bernstein('central force',r('1.567e-11')**2+r('1.075e-5')**2*b2-F2)
        bernstein('central rank',r('6.1e-12')**2+r('2.29e-6')**2*b2-R2)
        bernstein('central after charges',J-345*F2-r('31.25')*R2-r('.16692231009554017380')-r('7.078e-8')*b2)
    print('PASS trial and residual energies',n,flush=True)
if __name__=='__main__':
    prove(11)
    prove(9)
