"""Moment verification for adjacent Gaussian groups by polynomial integration."""
from center32 import R,n,Q,q,show,ctx,pol
from flint import arb_poly as Poly
from math import factorial,prod
from functools import lru_cache
ctx.prec=640
p=R.pi()
def phi(x):return (-x*x/2).exp()/(2*p).sqrt()
def den(x):return phi(x/5)/5
Z=R(0);One=R(1)
def iv(a,b):return n(a).union(n(b))
def hull(v):return v if isinstance(v,Poly) else Poly([v])
def mag(v):return Poly([abs(t).upper() for t in v])
def maj(v,w):return Poly([abs(v[i]).max(abs(w[i])).upper() for i in range(max(len(v),len(w)))])
def mul(U,V):
    w=None
    for a in [U.lower(),U.upper()]:
      for b in [V.lower(),V.upper()]:
        w=a*b if w is None else w.union(a*b)
    return w
def mean(P,M):
    assert len(P)<=len(M)
    return sum(c*M[i] for i,c in enumerate(P))
def hp(x,j,sign=-1):
    if sign==-1:
        W=x[0];c=W.mid();t=W-c
        K=[One,c]
        for i in range(1,j):K.append((c*K[-1]-K[-2])/(i+1))
        # Exact translations of normalized Hermite polynomials about both centers
        Y=[sum(K[k-B]*prod([t]*B)/factorial(B) for B in range(k+1)) for k in range(j+1)]
        return [Poly([Y[i-k]*prod([x[1]]*k)/factorial(k) for k in range(i+1)]) for i in range(j+1)]
    H=[hull(One),x]
    for i in range(1,j):H.append((x*H[-1]+H[-2])*(One/(i+1)))
    return H
@lru_cache(None)
def cheb(j):
    m,C=pol(j)
    A=[m-C[0]]
    for ci in C[1:-1]:A.append(-ci-A[-1])
    assert A[-1]==-C[-1]
    return m,A
def half(t,d,H=25):
    m,A=cheb(15)
    out=[Z]*(H+1)
    for i,coef in enumerate(A):
        u=t+d*i
        w=Q(u)/phi(u)
        M=[w,1-u*w]
        for j in range(2,H+1):M.append((j-1)*M[-2]-u*M[-1])
        out=[x+coef*y for x,y in zip(out,M)]
    assert all(x>0 for x in out)
    return [x/(m+R(0,1)) for x in out]
def sides(d,u,h=Z):
    return half(d/2+u-h,d),half(d/2-u-h,d)
def moments(l,r,x,y):
    def data(d,u):
        a,b=sides(d,u)
        h=a[0]+b[0]
        return [(x+(-1)**j*y)/h for j,(x,y) in enumerate(zip(a,b))],h
    M,h=data(l,y)
    N,_=data(r,x)
    def shifted(t):
        a,b=sides(l,y,t)
        return [(x+y)/h for x,y in zip(a,b)]
    return [u.union(v) for u,v in zip(M,N)],shifted(n('.354')),shifted(n('.708'))
class Tilt:
    def __init__(self,Y,w,b,extent,V,N=8):
        self.v=V
        self.h=hp(Y,N)
        self.C=[sum(self.h[i-j]*V[i] for i in range(2,N)) for j in range(3)]
        ht=hp(Poly([w+b,One]),N,1)
        m=V[N].upper()*(w*extent).exp()
        self.R=[ht[N-j]*m for j in range(3)]
        self.M=[mag(c)+z for c,z in zip(self.C,self.R)]
def Vals(lo,hi,vmin,vmax,mmin,mmax,K,N=8):
    out=[Z,Z,iv(vmin,vmax),iv(mmin,mmax),iv(0,K)]
    t=n(str(lo)).union(n(str(hi)))
    for i in range(5,N+1):
        w=abs(n(lo)).max(abs(n(hi)))
        if i%2==0:out.append(iv(0,K)*w**(i-4))
        else:out.append(iv(0,K)*t*w**(i-5))
    return [x/10**6 for x in out]
def evalrect(left,right,low,high,verbose=True):
    l,r,u,v=map(n,[left,right,low,high])
    d=l.union(r)
    assert l<r and 0<u<v
    M,EA,EB=moments(l,r,u/r,v/l)
    x0=(l/2+u/l).union(r/2+v/r)
    w0=(l/2-v/l).union(r/2-u/r)
    assert l*l>2*v and x0>0 and w0>0
    x=Poly([x0,One]);w=Poly([w0,-One])
    N=(x*w-1)*d;J=x*d
    U=(u/r).union(v/l)
    denF=mul(d,(l**2/4).union(r**2/4)-1-(mul(U,U)+2*mul(U,M[1])+M[2]));denE=mul(d,x0+M[1])
    assert denF>0 and denE>0
    A=Tilt(x,x0.upper(),n('.24'),n('.24'),Vals('-.030','.24',0,900,-7,216,52))
    B=Tilt(w,w0.upper(),n('.354'),n('.0313'),Vals('-.354','.0313',0,1000,-354,8,'126'))
    # B exponent bound at w0 positive, reflected displacements at most .0313
    LA=[Z,Z];EF=Poly([]);EE=Poly([])
    for T,y,z,sign in [(A,x,w,1),(B,w,x,-1)]:
        for i in range(2,8):
            G=(i+1)*z*z*T.h[i+1]-(y+i*z)*T.h[i]
            H=sign*((i+1)*z*T.h[i+1]-(i-1)*T.h[i])
            U=mul(mean(G,M),1/denF);V=mul(mean(H,M),1/denE)
            LA[0]+=mul(U,T.v[i]);LA[1]+=mul(V,T.v[i])
            if verbose and i<5:show('row '+str(sign)+' i'+str(i),U,V)
        a,b,c=T.R
        EF+=mag(y*(z*z-1))*a+mag(d*z)*b+mag(z)*c
        EE+=mag(x*w+1)*a+d*b+c
    # nonlinear exact remainders
    a,b,c=A.M;f,k,g=B.M
    D=mag(B.C[0]-A.C[0])+A.R[0]+B.R[0]
    inv=n('1.001')
    P=1-w*(x+d);Q=1-x*(w+d)
    R1=mag(P*A.C[1]+w*A.C[2])+mag(P)*A.R[1]+mag(w)*A.R[2]
    R2=mag(Q*B.C[1]+x*B.C[2])+mag(Q)*B.R[1]+mag(x)*B.R[2]
    NF=(mag(N)*D*D*n(".25")+D*maj(R1,R2)+2*d*b*k+c*k+b*g)*inv
    S=w*B.C[1]-B.C[2]
    S0=mag(w)*B.R[1]+B.R[2]
    U=S-(d+x)*A.C[1]+A.C[2]
    U0=S0+mag(d+x)*A.R[1]+A.R[2]
    U1=U-J*(B.C[0]-A.C[0])
    V0=U0+mag(J)*(B.R[0]+A.R[0])
    NE=((mag(S)+S0)*D*inv+maj(a*(mag(U)+U0),f*(mag(U1)+V0))+mag(J)*D*D*n(".25"))*inv
    F=mean(EF,EA)/denF;E=mean(EE,EA)/denE
    FF=mean(NF,EB)/denF;EE=mean(NE,EB)/denE
    print('box',left,right,low,high)
    show('mom',M[1],M[2],M[3],EA[0],EB[0])
    show('base',denF,denE)
    show('F linear tail nonlinear',LA[0]*10**6,F*10**6,FF*10**6)
    show('E linear tail nonlinear',LA[1]*10**6,E*10**6,EE*10**6)
    sw=R(0,1)
    ans=[10**6*(u+(v+w)*sw) for u,v,w in zip(LA,[F,E],[FF,EE])]
    show('F,E ppm',ans[0].lower(),ans[0].upper(),ans[1].lower(),ans[1].upper())
    return ans


def ownratio():
    H=n('.354');V=n('.001')
    for t in [n('.04')]:
        u=((H*H+4/(t*(1-t))).sqrt()-H)/2
        B=(u+H)*phi(R(0))*(-t*(1-t)*u*u/2).exp()*p*t/(p*t).sin()
        for r,lim in [(n('.000070'),n('.000163'))]:
            price=(V*((H*H+V)/2).exp()+(B*((r.log()+V/2)*(1-t)).exp()).sqrt())**2
            assert price<lim
            show("own at t",t,r,u,price)
def cross():
    d=n('7.31');e=n('9.45');D=n('8.83');h=n('.354');V=n('.001')
    B=(V/2).exp();l=1/d;t=h*l;m=n('.5');c=m-e*l*l
    J=m*m-l*l-(e*e+p*p)*l**4
    z=(D/2+e/D)*h
    A=B*(1+V/(h*h)*(z.exp()-z-1))
    G=c*d*d-h*d;f=lambda u:((u+t)**2+l*l).sqrt()
    S=f(c)+f(1-c)+t
    y=Poly([0,1]);W=f(m)
    F=(1+t+y)*((S/2+y)**2+l*l)+(1+2*t)*(((S+t)/2+y)**2+l*l)
    E=B*((1+t)*(W+t+y)+2*t*(W+t+y)+y*(W+y))
    def price(P):return max((a*factorial(j)/G**j).upper() for j,a in enumerate(P))
    assert J>0 and G>0 and c>0
    assert A*price(F)/J<n('4.32') and A*price(E)/m<n('1.453')
    show('cross',J,A,G,A*price(F)/J,A*price(E)/m)
def remote():
    h=n('6.90');j=n('7.25');M=n('.0000004')
    assert n("8.79")+n(".0313")<n("8.83")
    assert n("9.392")+n(".000070")<n("9.45")
    assert q(n("32.52"))-q(n("38.81"))>n("1e-11")
    assert -2*n("1e-11").log()+n(".001")<64
    assert n(".08")*(n("4.4")+25/n("38.81")+n(".17")/(n(".08")*n("3.75")))<n(".45")
    assert 20*(h+j+10)**3*(-h*j).exp()/M<n("2e-10")
    show('remote',20*(h+j+10)**3*(-h*j).exp()/M)

if __name__=='__main__':
    assert (n('.001')/2).exp()<n('1.001')
    assert n('.03')**3/4<n('7e-6') and n('.0313')**3/4<n('8e-6')
    assert n('.24')**2*n('.0009')<n('52e-6') and n('.354')**2*n('.001')<n('126e-6')
    for x,y in [("7.31","8.1"),("8.1","8.83")]:
        F,E=evalrect(x,y,"8.66","9.45",False)
        assert -3021<F<14818 and -3503<E<9770
    cross(); ownratio(); remote()
    print("PASS")
