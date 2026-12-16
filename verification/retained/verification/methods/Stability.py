"""Curvature on a convex set of fitted thirteen-group profiles.
Independent of the value calculation. Use python3 -B checks/run.py --stability.
"""
import Uniform as U
from Uniform import A,P,I,one,z,ctx,Common,inputs,sup,hull,panelbound,R
from matrix67 import err,lo,hi,mass,g,maxval,span

def travel(X,C):
    """Motion of the thirteen-panel trial at fixed source states."""
    B=err(A('4e-8'))
    assert all(t.degree()<=1 for t in X+sum(C,[]))
    q=[maxval(x,B) for x in X]
    v=[x[1] for x in X]
    gamma=[hi(g(x)) for x in q[1:-1]]
    assert v[0].is_zero() and v[-1].is_zero() and all(t>0 for t in v[1:-1])
    smooth=z;jumps=z
    rates=z;fourth=z;wrates=z;wfourth=z
    for i,(l,r,c) in enumerate(zip(q,q[1:],C)):
        assert 2*sum(sup(y(B)) for y in c[1:])<A('.42')
        u,w=min(v[i],v[i+1]),max(v[i],v[i+1])
        rem=sum(sup(y[1]) for y in c[1:])
        slope=sum((k*(k+1)//2)*sup(y(B)) for k,y in enumerate(c) if k>=2)
        low=c[1](B)-slope
        assert low>0 and c[0][1]-rem-2*w*(c[1](B)+slope)/(r-l)>0
        speed=c[0][1]+rem-2*u*low/(r-l)
        m=mass(hi(l),lo(r)); M=mass(lo(l),hi(r))
        smooth+=M*hi(speed)
        assert m>0 and M/m<A('1.001') and (g(l)+g(r))/m<A('1.64')
        rates+=sup(v[i+1]*g(r)-v[i]*g(l))**2/m
        L=c[0][1]+rem+2*(w-u)*(c[1](B)+slope)/(r-l)
        fourth+=M*hi(L)**4
        weight=5-2*(A('.969')*m).log()
        assert 0<weight<80
        wrates+=weight*sup(v[i+1]*g(r)-v[i]*g(l))**2/m
        wfourth+=M*weight**2*hi(L)**4
        if i:
            jump=sum((-1)**k*y(B) for k,y in enumerate(c))-sum(y(B) for y in C[i-1])
            assert A('6.12')<jump<9
            jumps+=gamma[i-1]*v[i]*hi(jump)
    assert smooth<A('.97371') and jumps<A('.97320')
    assert smooth+jumps<A('1.948') and sum(gamma)<A('.16')
    budget=A('1.425e-22')
    assert rates<A('.036') and fourth.sqrt()<A('1.020')
    assert (1+A('.969').sqrt())**2>A('3.93') and A('1.001')/A('.969')<A('1.02')**2
    assert 2*A('1.64')<1020*A('3.93')*A('.006')*A('.04')*A('6.12')
    label=(budget*((A('.036')+A('1.020'))/(4*A('1.08459e-7'))+1020)).sqrt()
    assert label<A('1.864e-8')
    assert wrates<A('.343') and wfourth.sqrt()<A('7.844')
    assert (A('.343')+A('7.844'))/4<A('2.047')
    weighted=(budget*(A('2.047')/A('1.08459e-7')+80*1020)).sqrt()
    assert weighted<A('5.198e-8') and (A(3).sqrt()+A('.42'))**2<5
    x=A('48.78')
    eta=4*I.Q(x/5)
    M=4*50*(x*g(x)+I.Q(x/5))+4*budget/A('.04')
    assert eta<A('4e-22') and 2*M+2*(1+A('7.044')**2)*eta<A('4e-18')
    final=(3*A('1.864e-8')**2+A('4e-22')).sqrt()+(A('5.198e-8')**2+A('4e-18')).sqrt()
    assert final<A('8.5e-8')
    print('PASS two receivers, weighted masses, weighted actions, root mean square error',wrates.str(8),wfourth.sqrt().str(8),final.str(8))


    print('PASS matched ranks, mass speed sum, action speed sum, total bound',rates.str(10),fourth.sqrt().str(10),label.str(10))
    tail=2*(A('.167')/A('.04')).sqrt()*(2*I.Q(A('48.78')/5)).sqrt()
    factor=A('1.948')**2/A('1.08459e-7')+4000+16/(A('.006')*A('.04')*A('6.12'))
    assert tail<A('5.4e-11')
    assert (budget*factor).sqrt()+tail+A('1.01e-10')<A('7.1e-8')
    print('PASS trial motion at fixed states, smooth and jump contributions',smooth.str(8),jumps.str(8))



def scalars():
    a=A
    # Passage from the retained comparison to a neighborhood at zero phase.
    gap=a("1.43e-22")
    assert (gap/(a('.006')*a('.04')*a('6.12')*a('1e-10'))).sqrt()*(a('41')*a('.016')/25).exp()+a('8e-8')<a('.000033')<a('.00005')
    assert (gap/(a('.00025')*a('6.5e-11'))).sqrt()+a('2.2')*a('4e-8')<a('.001')
    assert a('.039')*(a('49.18')-a('40.359'))<a('.35')
    assert a('.160')+a('4e-8')<a('.209') and a('.209')+a('.0002')<a('.21')
    assert max(a('.132')+a('.032'),a('.039')*(a('8.43')-a('.55'))-a('.0985'))<a('.209')
    # Mean and RMS from the two level-crossing inequalities.
    delta=a('1.425e-22');R=a('7.044')
    eps=delta/a('.08')
    L1=2*(eps*R/5).sqrt()
    A0=a('.167')/a('.04')
    C=A0*(1+(8+A0/25).sqrt())
    bound=eps+2*(eps*C).sqrt()
    D=a('2.61e-5')
    assert (R-5)**2>A0 and L1<a('1.01e-10')
    assert D**2>2*bound+2*D*(delta/a('.04')).sqrt()
    print('PASS mean, weighted and root mean square errors',L1.str(10),bound.str(10),D.str(8))
    # I67 section 3 at zero reweighting and enlarged support.
    ratio=(-a('6.15')*(a('6.15')-a('1.55'))).exp()
    assert a(1024)*ratio<a('.001')
    r=a('1.15')*ratio/a('.999')
    assert r*3**4*a(3).sqrt()*21**3<a('1e-6')
    assert r*4*3**5*19**2<a('1e-6')
    assert r*2*19**2*a('13.1')**8<1
    assert a(105)<a('1.8')**8 and a('.0025').exp()<a('1.004')
    assert a('.35')*a('1.2')/a(5).sqrt()<a('.19')
    assert (5+90*a(5).sqrt())/(a(24).sqrt()*a('.81'))<56

def test():
    U.N=0;ctx.cap=1;ctx.prec=640
    U.coeff=U.bernmat(0)
    scalars()
    A0=one/25; gap=A("1.43e-22"); B=err(A("4e-8"))
    X,C=inputs[13]; X=[P(x) for x in X];C=[[P(q) for q in row] for row in C]
    travel(X,C)
    orig=Common.full()[1][3:16]
    cent=[A(u[0][0]) for u in orig]
    assert (gap/A("1.08459e-7")).sqrt()<A("4e-8")
    assert all(one<q[1]<2 for q in X[2:12])
    assert all(abs(A(u[0][1]))<2 for u in orig)
    assert (A('1.425e-22')/A('.001')).sqrt()<A('3.78e-10')
    assert (A('1.425e-22')/A('.01')).sqrt()<A('1.20e-10')
    Q=[maxval(x,B) for x in X];cuts=list(Q)
    for i in range(1,13):
        assert sup(Q[i])<41 and cent[i]-cent[i-1]>A('6.54')
        if i in (1,12):cuts[i]=(1 if i==12 else -1)*span(A('40.359'),A('40.386'))
        else:
            assert abs(Q[i])<32 and g(Q[i])>A('1e-10') and abs(X[i][1])<2
            cuts[i]=X[i][0]+err(A('.001'))
        print('cut',i,cuts[i].str(10))
    assert sum(hi(g(q)) for q in cuts[1:-1])<A('.16')
    assert all(cent[i+1]-cent[i]<A('8.8') for i in range(12))
    assert A('1.01e-10')+((1000+121*A('.16')/A('.006'))*A('1.425e-22')).sqrt()<A('1e-9')
    panels=[]
    for i,(x,y,c) in enumerate(zip(cuts,cuts[1:],C)):
        s=I.panel(X[i],X[i+1],c,13,z)
        left=i<6
        l,r=(-y,-x) if left else (x,y)
        length=y-x
        assert length>6 and length<A('8.6')
        assert A.pi()**2+length**2*(max(z,lo(x),lo(-y))**2/2500-A('.22'))>0
        fl,fr,dl,dr=I.source(l,length).endpoints
        if left:fl,fr,dl,dr=fr,fl,dr,dl
        n=span(mass(hi(x),lo(y)),mass(lo(x),hi(y)))
        if i in (0,12):
            assert I.Q(A('48.78')/5)/n<A('3e-7') and l>40
            u=(1 if i==12 else -1)*span(A('44.594699'),A('44.625024'))
            rad=hi(A('.21')+sup(cent[i]-u))
            b=A('.039')/A('1.6')
            v=span(z,hi(b**2))
            m4=span(z,hi(24*b**4))
            m3=err((hi(v)*hi(m4)).sqrt())
        else:
            # Differentiate the paired trial along its phase at fixed conditional rank.
            assert max(sup(X[i][1]),sup(X[i+1][1]))<2 and Q[i+1]-Q[i]>6
            assert sum(sup(q[1]) for q in c)<2
            assert sum((k*(k+1)//2)*sup(q(B)) for k,q in enumerate(c))<A('.15')
            assert n>A('6.5e-11')
            d=A('.001')
            u=c[0][0]+s.mu+err(d)
            rad=hi(A('.21')+sup(cent[i]-u))
            H=max(rad,s.h)
            sd=s.var.sqrt()+err(d)
            v=sd**2
            m3=s.m3+err(3*H*d*hi(sd))
            m4=(s.m4+err(4*H**2*d*hi(sd))).intersection(span(z,1))
        assert rad<A('.35') and v<A('.005')
        panels.append(R(n=n,H=rad,var=P([v]),m3=P([m3]),m4=P([m4]),mu=u,fl=fl,fr=fr,dl=dl,dr=dr,left=hi(A('.21')+u-cent[i]),right=hi(A('.21')+cent[i]-u)))
    E=[]
    for i,(l,r) in enumerate(zip(panels,panels[1:])):
        d=r.mu-l.mu; ell=(l.n/r.n).log()
        dc=cent[i+1]-cent[i]
        assert dc>A('6.54') and dc*(dc/2-A('2.80'))>abs(ell)
        jump=lo(dc-A('.42'))
        assert jump>A('6.12') and d>A('6.5') and d<A('8.8') and abs(ell)<A('1.55')*(d-A('.35'))
        u=d/2+ell/d;v=d/2-ell/d
        assert all(A('1.8')<t<A('5.85') for t in (u,v))
        w=z if i in (0,11) else A(orig[i+1][0][0]-orig[i][0][0])
        align=w*(g(cuts[i+1])/(A0*jump)).sqrt()
        E.append(R(d=P([d]),u=P([u]),v=P([v]),jump=jump,p=align))
    assert panels[-1].mu-panels[0].mu+panels[-1].right+panels[0].left<90
    for i,t in enumerate(panels):
        assert all(t.n>r.n or t.n>w.n for r in panels[:i] for w in panels[i+1:])
    ctx.prec=160
    G=[[z,z,z] for _ in panels]
    for i,e in enumerate(E):
        U.pair(e,panels[i],panels[i+1],z,A('.42'),A('.90'),A('.35'),A('1.21'))
        for j in (0,1):
            for k0 in range(3):G[i+j][k0]+=hull(e.L[j][k0])
        print('pair',i,*[(hull(x)+err(y)).str(6) for x,y in zip(e.means,e.sigma)],hull(e.energy).str(6))
    def center(s,u):
        t=panelbound(s)
        h=t.h
        x=(5+2*h*h+u[0]).sqrt()
        y=(19+6*h*h+u[1]).sqrt()
        z0=(97+24*h*h+u[2]).sqrt()
        main=(hi(t.var)*x*x+sup(t.m3)*x*y+hi(t.m4)*y*y/4).sqrt()
        return hi((main+hi(t.m4).sqrt()*h*(z0/6+56*h))**2*A('1.004'))
    lam=max(center(s,y) for s,y in zip(panels,G))
    print('lambda',lam.str(10));assert lam<A('.080')
    from matrix67 import add,mult
    k=A('.039');w=A('.0002');beta=A('.975');penalty=A('.01')
    c=A('.60');delta=A('1e-6')
    C=(1+w)/k
    L=A0**2*5/(3*(k+c))
    W=1+5*A('.080')/(2*(k+c))
    F=W*delta+(1+1/w)*delta**2/k+25*L/7
    T=L/7
    Y=[[beta if i==j else z for j in range(12)] for i in range(12)]
    def charge(row,b):
        for i,x in row.items():
            for j,y in row.items():
                if i<=j:Y[i][j]-=b*x*y
    theta=[];rows=[]
    for i,s in enumerate(panels):
        x={i-1:(s.fl/(A0*E[i-1].jump)).sqrt()} if i else {}
        y={i:(s.fr/(A0*E[i].jump)).sqrt()} if i<12 else {}
        h=add(y,mult(-one,x));theta.append(h)
        m=add(mult(s.dl,x),mult(s.dr,y));rows.append(mult(A0,m))
        charge(h,F);charge(m,-T)
    for i,e in enumerate(E):
        ph=[hull(t).sqrt() for t in e.phi]
        y=add(mult(ph[1],theta[i+1]),mult(-ph[0],theta[i]))
        charge(y,W*hi(hull(e.energy)))
        for j in (0,1):
            rows[i+j]=add(rows[i+j],mult(-ph[j]*(hull(e.means[j])+err(e.sigma[j])),y))
    for row in rows:charge(row,C)
    charge({i:e.p for i,e in enumerate(E)},-penalty)
    M=[[Y[min(i,j)][max(i,j)].mid() for j in range(12)] for i in range(12)]
    for i in range(12):
        r=sum(Y[min(i,j)][max(i,j)].rad() for j in range(12))
        M[i][i]-=r
        print('diag',i,Y[i][i].str(8),'debit',r.str(8))
    margins=[]
    for i in range(12):
        pivot=M[i][i];print('pivot',i,pivot.str(8))
        margins.append(lo(pivot))
        assert pivot>0
        for j in range(i+1,12):
            for k0 in range(j,12):M[j][k0]-=M[i][j]*M[i][k0]/pivot
    assert min(margins)>A('.029')
    print('PASS physical chord, minimum pivot',min(margins).str(8))
if __name__=='__main__':test()
