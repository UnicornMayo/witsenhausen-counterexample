"""Signed pair and derivative estimates from six overlap moments. See the low-degree note."""
from measurements import cp, R, P, r, iv, pm, lo, hi, half, factorial, extent, precise, errxy, cap, pointint
from derivatives import counts, poly_he

def compact(d,l,m,n,force=None,inside=None,scaled=False):
    u=1/d
    u2=u*u
    du,dw=hi(u),hi(u2)
    z=extent(l)
    assert 6<d<r(9.01) and z<r(8.71)
    assert all(hi(v[1])<r('.01') and v[5]>0 for v in (m,n))
    # Absolute moments of orders 6 to 24 are at most the sixth.
    assert lo(d)**2>23+z and lo(d)**2>2*hi(d)+3+z
    mom=precise(d,l,6)
    M=hi(mom[6])
    powers=[hi(x).sqrt() for x in mom[::2]]+[M.sqrt()]*9
    mom.extend([pm(M),iv(0,M)]*4)
    def avg(p):
        assert p.degree()<=14
        return sum(t*mom[j] for j,t in enumerate(p))
    def norm(*ps):
        degree=max(p.degree() for p in ps)
        assert degree<=12
        return hi(sum(max(hi(abs(p[i])) for p in ps)*powers[i] for i in range(degree+1)))
    def beta(p):return X*p-u2*p.derivative()
    def alpha(p):return Y*p+u2*p.derivative()
    X,Y,v=P([half,1]),P([half,-1]),P([0,1])
    def fields(S,o,x,y):
        h=extent(S[0])
        assert 0<h<r('.365')
        upper=hi(d)*(half+hi(o*mom[1]))
        assert upper>0
        g=hi(S[5]*(upper+half).exp()*(cp.PI/(8*upper)).sqrt()/(1-h))
        H=[P([1]),x]
        for j in range(1,6):
            H.append(x*H[-1]-j*u2*H[-2])
        A=B=C=P([0])
        T=L=R(0)
        for j in range(2,6):
            w=S[j-1]*(o*d)**j/factorial(j)
            A+=w*H[j]
            B+=w*j*u2*H[j-1]
            C+=w*j*(j-1)*u2**2*H[j-2]
            if force is None:
                T+=w*avg((y*y-u2)*H[j+1]-j*u2*y*H[j]-j*u2**2*H[j-1])
                L+=w*avg((j-1)*u2*H[j]-y*H[j+1])
        if force is None:
            T+=pm(g*(norm(x*(y*y-u2))+norm(y)*(du+dw)))
            L+=pm(g*(norm(x*y+u2)+du+dw))
        return A,B,C,g,T,L
    a,b,c,g,ta,la=fields(m,1,X,Y)
    f,k,q,h,tb,lb=fields(n,-1,Y,X)
    D=X*Y-u2
    da=f-a
    dd=g+h
    dr=hi((g*g+h*h).sqrt())
    C=r('.005').exp()
    center=(a[0]+f[0]).mid()/2
    assert center>r('-.5')
    rdev=norm(a-center,f-center)+dr
    I=X*b-c
    O=(1+Y)*k-q
    if force is not None:
        counts['edge']+=1
        assert r('6.07')<d<r('8.2') and z<8
        if scaled:
            K=[P([1]),X]
            for j in range(1,6):K.append(X*K[-1]-j*u2*K[-2])
        else:K=poly_he(d*X,6)
        di=(3*du/2+dw)*g
        do=(5*du/2+dw)*h
        G0=cap(pointint(d,l)[0],iv(cp.PI*(-(z*z+cp.PI**2)/(2*lo(d)**2)).exp(),cp.PI))
        W=iv(hi(d)*(-hi(d)**2/8-hi(l)/2).exp()*lo(G0)/(2*cp.PI).sqrt(),
             lo(d)*(-lo(d)**2/8-lo(l)/2).exp()*hi(G0)/(2*cp.PI).sqrt())
        den=avg(D)
        assert den>0
        if lo(force)>0:
            w1=iv(lo(force)/hi(d)/hi(den),hi(force)/lo(d)/lo(den))
            if inside:w1=iv(lo(w1)*(-hi(l)).exp(),hi(w1)*(-lo(l)).exp())
            W=cap(W,w1)
        assert W>0
        ans=[]
        s=extent(m[0])
        for j in range(2,7):
            if scaled:
                p=K[j]
                t=K[j-1]*(j*u2)
                # H_j = He_j(d X)/d^j. Bound the common mass factor after scaling.
                assert lo(d)**2>4*(j+1) and force>0
                Wj=iv(hi(d)**(j+1)*(-hi(d)**2/8-hi(l)/2).exp()*lo(G0)/(2*cp.PI).sqrt(),
                      lo(d)**(j+1)*(-lo(d)**2/8-lo(l)/2).exp()*hi(G0)/(2*cp.PI).sqrt())
                w1=iv(lo(force)*lo(d)**(j-1)/hi(den),hi(force)*hi(d)**(j-1)/lo(den))
                if inside:w1=iv(lo(w1)*(-hi(l)).exp(),hi(w1)*(-lo(l)).exp())
                Wj=cap(Wj,w1)/factorial(j-1)
            else:
                p=K[j]*(R(1)/factorial(j-1))
                t=K[j-1]*(R(j)*u/factorial(j-1))
                Wj=W
            U=Y*p-t
            L=p*(I-O)+t*(k+b)
            Z=U*da
            n1,n2=norm(p),norm(t)
            df=norm(U)*dd+n1*(di+do)+n2*du*dd
            db=du*s*(norm(p*X)+du*s*n1+n2)*dd
            dz=C*(norm(p*da)*(norm(I)+di)+norm(t*da)*(norm(b)+du*g))
            val=avg(U)+avg(L+beta(Z))/(1+center)
            rem=C*(df+db+dz+norm(L,L+Z)*rdev/(1+center))
            ans.append(Wj*(val+pm(rem)))
        return ans,W
    def ball(p,e):return (norm(p),e)
    Delta=ball(da,dd)
    W=ball(v*da,dd)
    R0=(norm(a,f),dr)
    def estimate(t,A,B,J,res):
        # t + beta*A + alpha*B - alpha*beta*J.
        v0=avg(t+beta(A)+alpha(B)-alpha(beta(J))*half)
        size=norm(t+A,t+B)+norm(J)/4
        return v0/(1+center)+pm(C*(res+size*rdev/(1+center)))
    U=(u2-Y*(1+X))*b+Y*c
    V=(u2-X*(1+Y))*k+X*q
    cost=(errxy(Delta,Delta)/4+errxy(W,W))/4
    cost+=errxy(Delta,(norm(U,V),(3*du+3*dw/2)*dr))
    cost+=2*errxy(ball(b,du*g),ball(k,du*h))+errxy(ball(c,dw*g),ball(k,du*h))+errxy(ball(b,du*g),ball(q,dw*h))
    ft=estimate(2*b*k-c*k-b*q,da*U,-da*V,D*da**2,cost)
    def energy(A,I,F0,F1,t,g,h,sign):
        ac=A[0].mid()
        assert ac>r('-.5')
        Z=sign*I*da
        di=(3*du/2+dw)*g
        df=3*dd/2+di+(5*du/2+dw)*h
        res=C*errxy(ball(I,di),Delta)+C/(1+ac)*norm(Z)*(norm(A-ac)+g)
        res+=errxy(R0,(norm(F0,F1),df))
        return estimate(Z*(1/(1+ac)),-a*F0,-f*F1,t*da**2,res)
    J=Y*k-q
    L=I-O
    B=J-(1+X)*b+c
    fl=energy(a,I,Y*da+L,L,Y,g,h,1)
    fr=energy(f,J,B,B-X*da,X,h,g,-1)
    T0,L0,R1=avg(D),avg(Y),avg(X)
    assert min(lo(w) for w in (T0,L0,R1))>0
    return [1+(ta+tb+ft)/T0,1+(la-lb+fl)/L0,1+(lb-la+fr)/R1]
