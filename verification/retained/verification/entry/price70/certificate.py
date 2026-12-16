"""Trial pricing by projection and interpolation of scalar energies."""
from flint import arb as R,arb_poly as P,ctx
from pathlib import Path
from types import SimpleNamespace
from math import comb
import json,hashlib,os
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=196
Z=R(0);I=R(1); pi=R.pi(); a=I/25
root=Path(__file__).resolve().parent
def r(x):return R(str(x))
def mag(x):return abs(x).upper()
def pm(t):return R(0,mag(t))
def phi(x):return (-x*x/2).exp()/(2*pi).sqrt()
def Q(x):return (x/R(2).sqrt()).erfc()/2
def gamma(x):return phi(x/5)/5
def show(tag,*vals,n=13):
    print(tag,*(z.str(n) if isinstance(z,R) else z for z in vals),flush=True)
def load(f,d):
    v=(root/f).read_bytes()
    assert hashlib.sha256(v).hexdigest()==d
    return json.loads(v)
def total(v):return sum((mag(x) for x in v),Z)
def dot(u,v):
    assert len(u)==len(v)
    return sum((x*y for x,y in zip(u,v)),Z)
def basis(n,x,wide):
    B=[I,x]
    for j in range(1,n):
        B.append(2*x*B[j]-B[j-1] if wide else ((2*j+1)*x*B[j]-j*B[j-1])/(j+1))
    return B
def trial(n):
    if n==9:
        raw=load('basis.json','16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9')['coarse']
        assert len(raw)==21 and all(len(x)==92 for x in raw)
        for j,v in enumerate(raw):
            assert all(v[k]==(-1)**(j+1)*v[9-k] for k in range(10))
            assert all(v[10+9*i+k]==(-1)**(j+k+1)*v[10+9*(8-i)+k] for i in range(9) for k in range(9))
        Y=basis(20,P([0,I/r('3.8')]),True)
        col=[dot(Y,z)*r('1e-14') for z in zip(*raw)]
        return SimpleNamespace(n=9,length=r('3.38'),q=col[:10],T=[col[10+9*i:19+9*i] for i in range(9)])
    assert n==11
    raw=load('trial.json','5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67')
    assert len(raw)==6
    right=[P([r(x['r']),r(x['speed'])]) for x in raw]
    T=[]
    for i in range(-5,6):
        x=raw[abs(i)]
        u=list(map(R,x['c']));w=list(map(R,x['v']))
        assert len(u)==19 and len(w)<=19
        w+=[Z]*(19-len(w))
        if i==0:assert all(z.is_zero() for z in u[::2]+w[1::2])
        s=-1 if i<0 else 1
        T.append([P([s**(j+1)*e,s**j*f]) for j,(e,f) in enumerate(zip(u,w))])
    left=[P([-p[0],p[1]]) for p in right[::-1]]
    return SimpleNamespace(n=11,length=r('.06'),q=left+right,T=T)

def geometry(t,rho,ncells):
    H=t.length*(rho-1/rho)/2
    A=t.length*(rho+1/rho)/2
    h2=Z.union(H*H)
    def evaluate(p):
        x=y=Z
        for z in reversed(p.coeffs()):
            x,y=z+b*x-h2*y,x+b*y
        return x,H*y
    rec=[]
    for j in range(ncells):
        b=R(j).union(R(j+1))*A/ncells
        end=[evaluate(x) for x in t.q]
        lens=[evaluate(x-y) for x,y in zip(t.q[1:],t.q)]
        centers=[evaluate(v[0]) for v in t.T]
        gaps=[evaluate(y[0]-x[0]) for x,y in zip(t.T,t.T[1:])]
        dev=[tuple(total(v) for v in zip(*(evaluate(p) for p in row[1:]))) for row in t.T]
        for i,(x,y) in enumerate(lens):
            os=end[i:i+2];cx,cy=centers[i];dx,dy=dev[i]
            X=max(mag(e) for e,f in os);Y=max(mag(f) for e,f in os)
            massang=mag(y)/x.lower()+ (mag(x)*Y+X*mag(y))/25
            ext=massang+dy*(15+dx)
            near=[];far=[]
            for k in [i-1,i]:
                if k<0 or k>=t.n-1:continue
                d,l=gaps[k]
                D=mag(d);L=mag(l)
                near.append(massang+D*L/2+D*dy+dx*(L+dy))
                o=i+1 if k==i else i-1
                l2,y2=lens[o]
                R0=max(mag(e+f) for (e,_),(f,_) in zip(os,end[o:o+2]))
                U=max(mag(f) for e,f in end[o:o+2])
                far.append(((mag(l2)+mag(y2))/x.lower()).log()+(R0*max(mag(x),mag(l2))+U**2)/50)
            rec.append([X,Y,mag(cx)+dx,mag(cy)+dy,mag(x),mag(y),dx,dy,-x.lower(),massang,ext,max(mag(v) for v in near),max(mag(v) for v in far),
                        max(mag(d) for d,l in gaps),max(mag(l) for d,l in gaps),-min(d.lower() for d,l in gaps)])
    vals=[max(v.upper() for v in w) for w in zip(*rec)]
    show('geo',t.n,rho,H,A,*vals,n=6)
    return vals

def init(t,order,grid):
    t.grid=grid
    t.nodes=[]
    d=len(t.T[0])-1
    for j in range(order-1,-1,-1):
        u,w=R.legendre_p_root(order,j,weight=True)
        assert -1<u<1 and w>0
        if t.nodes:assert u>t.nodes[-1][0]
        e=basis(d+1,u,t.n==9)
        if t.n==9:
            p=[u+1,(u*u-1)/2]+[(e[k+1]-(-1)**(k+1))/(2*(k+1))-(e[k-1]-(-1)**(k-1))/(2*(k-1)) for k in range(2,d+1)]
        else:
            p=[u+1]+[(e[k+1]-e[k-1])/(2*k+1) for k in range(1,d+1)]
        t.nodes.append((u,w,e[:-1],p))
    t.full=[R(2)]+[R(2)/(1-j*j) if t.n==9 and j%2==0 else Z for j in range(1,d+1)]
    t.Y=[R(j)/grid for j in range(-55*grid,55*grid+1)]
    t.weights=[phi(y)/grid for y in t.Y]

def evaluate(t,b):
    # Real discrete source. Integrate the refitted law and the scores
    # on a common lattice. The lattice is centered in physical coordinates.
    Y=t.Y;size=len(Y)
    m0=[Z]*size;m1=[Z]*size; table=[]
    q=[p(b) for p in t.q];prev=None
    for i,row in enumerate(t.T):
        l,h=q[i:i+2]
        x=(l+h)/2;d=(h-l)/2
        c=[p(b) for p in row]
        motion=c[:];motion[0]-=x;motion[1]-=d
        jump=None if prev is None else dot(c,[(-1)**j for j in range(len(c))])-prev
        prev=sum(c)
        whole=2*a*d*dot(motion,t.full)
        W=int(c[0].mid().floor().unique_fmpz())
        assert abs(c[0]-W)<r('1.01')
        start=(55+W-17)*t.grid; stop=(55+W+17)*t.grid+1
        assert 0<=start<stop<=size
        records=[]
        for u,w,e,integ in t.nodes:
            source=x+d*u
            s=dot(c,e)
            m=gamma(source)*d*w
            assert m>r('1e-21') and abs(s-W)<r('1.18')
            y0=Y[start]
            g=(s*(y0-s/2)).exp();r1=(s/t.grid).exp()
            records.append((s,m,s-source,2*a*d*dot(motion,integ),g,r1))
            v=m*g
            for k in range(start,stop):
                m0[k]+=v
                m1[k]+=s*v
                v*=r1
        table.append((start,stop,records,jump,whole))
    fit=[]
    for u,v in zip(m0,m1):
        assert u>0 or u.is_zero()
        fit.append(v/u if not u.is_zero() else Z)
    J=F2=R2=Z;prev=None
    for i,(start,stop,records,jump,whole) in enumerate(table):
        msum,num=Z,Z
        for s,m,z,primitive,v,h in records:
            price=force=Z
            for k in range(start,stop):
                diff=s-fit[k]
                v1=diff*t.weights[k]*v
                cost=v1*diff
                price+=cost
                force+=2*v1+(Y[k]-s)*cost
                v*=h
            val=price+a*z*z
            J+=m*val
            F2+=m*(force+2*a*z)**2
            num+=m*(val+primitive)
            msum+=m
        cur=num/msum
        if i:
            assert jump>6
            R2+=gamma(q[i])/(a*jump)*(prev-cur)**2
        prev=cur-whole
    return J,F2,R2


def params(n):
    if n==9:return 224,r('1.60'),30,30
    assert n==11
    return 48,R(20),44,40
def generate(n):
    N,rho,q,grid=params(n)
    t=trial(n)
    init(t,q,grid)
    assert N%2==0
    for j in range(N//2):
        b=t.length*((2*j+1)*pi/(2*N)).cos()
        J,F2,R2=evaluate(t,b)
        assert abs(F2)<r('2e-12') and abs(R2)<r('2e-12')
        assert abs(J)<1
        print('sample',n,j,*[x.str(48).replace(' ','') for x in (J,F2,R2)],flush=True)
    print('PASS real samples',n,flush=True)
