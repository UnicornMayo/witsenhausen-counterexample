"""Two-step test, using the scalar arithmetic of the Gaussian supplement. Requires python-flint 0.9.0."""
import sys
if not __debug__: raise RuntimeError('Enable assertions')
if len(sys.argv)==1:sys.argv.append("5")
from Bridge import A,V,N,data,panel,hi,chord
F=range(4)
D=list(map(A,['.625','1','1','.625']))
beta=A(25)/A('.285')
g=A(10)/11-A('.0181')
k=A('2.5609'); h=A('1.032')
def dot(v,w): return sum(x*y for x,y in zip(v,w))
def inputs(short,sign):
    x,row,b=data(short,sign)
    m=len(row)//2
    groups=[panel(x[i],x[i+1],row[i],b)for i in range(m-2,m+3)]
    c=(2*A.pi()).sqrt().sqrt()
    edges=[]
    for j in F:
        l,r=groups[j:j+2];q=V(x[m-1+j])
        d=r['mu']-l['mu']; jump=r['left']-l['right']
        u=d/2+(l['mass']-r['mass'])/d;v=d-u
        f=(-u*u/4).exp()/c;t=(-v*v/4).exp()/c
        price=5/jump.sqrt()
        scale=price*(-q*q/100).exp()/(c*A(5).sqrt())
        e=(d,5*(A('.461')*d-A('.875')),u,v,f,t,
           (l['facR']/2).exp()*price,(r['facL']/2).exp()*price,
           l['h']*(1-l['a1']),r['h']*(1+r['a1']),scale)
        edges.append(e)
    return edges

def response(edges,sigma=A('1.5')):
    diag=[g]*5; weight=[beta]*4
    ends=[]
    for i,j,e,sign in [(0,1,0,-1),(4,3,3,1)]:
        d,c,u,v,f,t,*_=edges[e]
        if sign<0: u,v,f,t=v,u,t,f
        q=t*t
        a=k-sigma*d*q
        r=h-c*v*q; s=h-c*d*q
        diag[i] -= A('.052')+r*s/a
        diag[j] += c*u*f*f*s/a
        weight[e] -= r*c*u/a
        ends.append((i,j,e,sign,a,-sign*r,sign*c*u*f*t,-sign*sigma*d*t))
    def load(j):
        x=[D[i]*int(i==j)for i in F]
        w=[V()for _ in range(5)]
        z=[V()for _ in range(5)]
        for i,(d,c,u,v,f,t,l,r,H,J,price) in enumerate(edges):
            if i!=j:continue
            w[i]+=l*x[i];w[i+1]-=r*x[i]
            z[i]-=A('.2')*H*w[i]
            z[i+1]+=A('.2')*J*w[i+1]
        y=[]
        for i,(d,c,u,v,f,t,*_)in enumerate(edges):
            e=t*w[i+1]-f*w[i]
            y.append(e)
            z[i]+=c*u*f*e;z[i+1]+=c*v*t*e
        U=[]
        for i,j,e,sign,a,b,b1,q in ends:
            l=-A('.129')*w[i]+q*y[e]
            U.append(l)
            z[i]-=sign*A('.012')*w[i]+b*l/a
            z[j]-=b1*l/a
        return x,w,y,U,z
    L=[load(i)for i in F]
    def raw(i,j):
        x,w,y,U,_=L[i];X,W,Y,R,_=L[j]
        p=edges[i][-1]*D[i];P=edges[j][-1]*D[j]
        b=(1,-1,-1,1);r=(1,-3,3,-1)
        return (A('.9314')*dot(x,X)+A('.48')*p*P
            -A('.03')*b[i]*b[j]-A('.02')*r[i]*r[j]
            -A('.015')*dot(w,W)-A('.004')*(w[0]*W[0]+w[-1]*W[-1])
            -sigma*sum(edges[a][0]*y[a]*Y[a] for a in F)
            -sum(U[a]*R[a]/end[4]for a,end in enumerate(ends)))
    # Eliminate both directions towards the middle. Positive weights suffice.
    pressure=[[row[-1][i] for row in L]for i in range(5)]
    terms=[]
    for i,j,e in [(0,1,0),(4,3,3),(1,2,1),(3,2,2)]:
        f,t=edges[e][4:6]
        if i>j:f,t=t,f
        W=weight[e]; a=diag[i]+W*f*f
        g1=W*f*t/a
        terms.append((a,pressure[i]))
        diag[j]+=W*t*t*diag[i]/a
        pressure[j]=[v+g1*u for v,u in zip(pressure[j],pressure[i])]
    terms.append((diag[2],pressure[2]))
    def entry(i,j):
        return raw(i,j)-sum(u[i]*u[j]/a for a,u in terms)
    return [[entry(min(i,j),max(i,j))for i in F]for j in F]

def verify(short,sign):
    edges=inputs(short,sign)
    for d,c,u,v,*_ in edges:
        assert d.min()>A('6.5') and hi(d.p)+d.r<A('8.72')
        assert min(u.min(),v.min())>A('2.91')
    W=response(edges)
    R=[[int(i==j)-56*W[i][j]+640*dot(W[i],W[j])for j in F]for i in F]
    full=sum(dot(r,r)for r in R)
    p=[e[-1]for e in edges]
    v=[d*a for d,a in zip(D,p)]
    n=dot(v,v)
    print('short'if short else 'long','positive'if sign>0 else 'negative')
    for name,y,a,c,d in [('full',full,'.209','.981133','0')]:
        left=y.p(-1);right=y.p(1)
        rem=hi(chord(y.p))+y.r
        print(' ',name, 'zero, end, quotient upper',*(z.str(12)for z in [left,right,rem]))
        assert left<A(a) and right<A(c) and rem<A(d)
        # (1-t)*a + t*c + 4t(1-t)*d <= c
        assert 4*A(d)<A(c)-A(a)
    assert full.p(1)<A('.208815') if not short else full.p(1)<A('.981133')
    assert A('.49')<n.min() and hi(n.p)+n.r<A('.563')
    print('  reading norm squared',n.min().str(10),(hi(n.p)+n.r).str(10))
if __name__=='__main__':
    assert N in (5,6,7,8)
    print("Interpolation degree",N,"with 420-bit real balls.")
    a=A('.000169')
    assert (1-56*a+640*a*a)**2>A('.981133')
    assert A('.48')*A('.49')>A('56')/640
    for short in [True,False]:
        for sign in [1,-1]: verify(short,sign)
    print("PASS original 1.5 debit. One negative direction before pricing.")
    print("PASS scaled central cut bound .000169")
