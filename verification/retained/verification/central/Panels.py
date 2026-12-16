"""The scalar part of the comparison, using the same polynomial and moment bounds."""
from Bridge import A, V, N, data, panel, load, root, nrm
from math import comb

def lower(y):
    # (1-x^2) is nonnegative, so remove the error before using Bernstein.
    from Bridge import L
    p=y.p-L*y.r
    q=[sum(p[j]*(comb(j,i)*(-1)**(j-i)*2**i)for j in range(i,N+1))for i in range(N+1)]
    return min((sum(q[j]*comb(i,j)/comb(N,j) for j in range(i+1))).lower()for i in range(N+1))
def upper(y):return -lower(-y)
def mag(y):return max(upper(y),upper(-y))

def check(short,sign,tab):
    x,row,basis=data(short,sign)
    n=len(row); m=n//2
    shift=A(0) if short else A(load(root)[4])
    P={i:panel(x[i],x[i+1],row[i],basis)for i in range(m-1,n)}
    X=list(map(V,x)); C=[list(map(V,z))for z in row]
    def require(name,v):
        assert v>0,(short,sign,name,i,v)
        tab[name]=min(tab.get(name,v.lower()),v.lower())
    for i in range(m,n):
        p=P[i]; h=p['h']; c=C[i]
        q=X[i] if i>m else V([0])
        neg=max(A(0),-lower(q))
        require('length',lower(2*h)-5)
        require('gap',lower(A.pi()**2+4*h*h*((q*q-neg*neg)/2500-A('.22'))))
        corr=[z*(k*k if short else k*(k+1)//2) for k,z in enumerate(c) if k>=2]
        for u in [c[1]-h*A('.027'),h*A('.036')-c[1]]:
            require('slope',min(lower(u+corr[0]),lower(u-corr[0]))-sum(map(mag,corr[1:])))
        width=p['right']-p['left']
        require('range',A('.26')-upper(width))
        for side in (-1,1):
            require('centered',A('.24')-upper(width-A('.027')*h*(1+side*p['a1'])))
        center=c[0]+(shift if i==n-1 else 0)
        require('offset',A('.12')-mag(center-p['mu']))
        for tr in (p['right'],p['left']):
            require('band',A('.15')-mag(tr-center))
            require('diameter',A('45')-mag(tr))
        dc=center-C[i-1][0]; d=p['mu']-P[i-1]['mu']
        require('center gap',lower(dc)-A('6.54'))
        require('mean gap',A('8.72')-upper(d))
        require('offset lo',lower(dc-d))
        require('offset hi',A('.04')-upper(dc-d))
        for j in (i-1,i+1):
            if j==n:continue
            D=(P[j]['mu']-p['mu'])*(j-i)
            u=D/2+(p['mass']-P[j]['mass'])/D
            require('crossing',lower(u)-A('2.91'))
            require('tilt',A('11.9')-upper(h*(u+A('.007')-q/10)))
if __name__=='__main__':
    print('Degree',N,'minimum certified slacks in millionths, rounded down.')
    for short in (True,False):
        tab={}
        for sign in (-1,1):check(short,sign,tab)
        print('Short' if short else 'Long (covers 11 and 13)')
        for name,val in tab.items():print('  %-12s'%name, int((val*10**6).floor().unique_fmpz()))
    print('PASS both signs and both wings using the actual end restriction.')
