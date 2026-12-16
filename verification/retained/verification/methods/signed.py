"""Signed tests for a common phase after the two wings have been enclosed."""
from pathlib import Path
import json,hashlib
from flint import arb as R,arb_poly as P
E=Path(__file__).resolve().parents[2]
def r(x):return R(str(x))
def hi(x):return x.upper()
def lo(x):return x.lower()
def mag(x):return hi(abs(x))
def pm(x):return R(0,mag(x))
def g(x):return (-x*x/50).exp()/(50*R.pi()).sqrt()
def den(x):return g(mag(x)).union(g(lo(abs(x)).max(R(0))))
def polys():
    data=(E/'verification/entry/price70/basis.json').read_bytes()
    assert hashlib.sha256(data).hexdigest()=='16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9'
    a=json.loads(data)['coarse']
    # A uniform minimum length from Chebyshev coefficients, including the
    # interval across zero. The endpoints given to the comparison agree.
    assert len(a)==21 and all(len(row)==92 for row in a)
    assert all(row[9-i]==(-1)**(k+1)*row[i] for k,row in enumerate(a) for i in range(5))
    gaps=[[u-v for v,u in zip(row[:9],row[1:10])] for row in a]
    assert min(d-sum(map(abs,t)) for d,*t in zip(*gaps))>650*10**12
    pol=[P([1]),P([0,1/r("3.8")])]
    while len(pol)<21:pol.append(2*pol[1]*pol[-1]-pol[-2])
    v=[sum(x*t for x,t in zip(col,pol))*r('1e-14') for col in zip(*a)]
    return v[5:10],v[46:91:9]
def signed(B,S,V,projection,ramp,width):
    F,C=polys()
    arm=r(width)
    sig=[R(0),R(0)]
    bracket=B+pm(arm)
    assert r('.055')<bracket<r('3.38')
    radius=[];cover=[];shifts=[];products=[]
    # The added cut on a short wing is shared, so it contributes zero.
    for j,(o,A,pr) in enumerate(zip((1,-1),S,projection)):
        m=A.n
        mid=B.mid()
        def miss(a,b,t,z):
            return (P([a+(b-a)*mid,b-a])-t(P([o*mid,o])))(B-mid)+z
        Z=o*bracket
        def rng(p):return p(P([Z.mid(),1]))(Z-Z.mid())
        X=[rng(p) for p in F]
        d0,_,q0,_=ramp(R(0))[j]
        d1,_,q1,_=ramp(R(1))[j]
        for i in range(m):
            err=miss(q0[i],q1[i],F[i],pr[i])
            der=rng(F[i].derivative())
            gap=rng(C[i+1]-C[i])
            assert der>0 and gap>0
            w=hi(mag(err)+arm*mag(der))
            shifts.append(w)
            products.append(hi((mag(X[i])+w)*w))
            for k,sgn in enumerate([-1,1]):
                dif=err-o*sgn*arm*der
                sig[k]+=o*gap*dif*den(X[i]+R(0).union(dif))
        for i in range(m+1):
            a0=sum(d0[:i],R(0))
            a1=o+sum(d1[:i],R(0))
            off=miss(a0,a1,C[i],pr[m+i-1] if i else R(0))+pm(arm*mag(rng(C[i].derivative())))
            radius.extend([mag(off),mag(off+o*V[4+o*i][0])])
        if m==4:
            cover.append(lo(A.alpha-(rng(F[4]-C[4])-off)))
            assert rng(F[4]-C[4])-off>0
        else:
            assert m==3 and o==1 and bracket>r('1.64')
            assert A.alpha>r('3.68')
            # The last added action is exactly C[4](b).
    # One weighted cut norm controls every panel, including the middle one.
    U=max(shifts)
    Vmax=max(products)
    assert U<r(".02")
    A0=r("20")
    h=r("6")
    assert r("6.50")-2*U>h
    rho=(-h*(A0+h/2)/25).exp()
    norm=hi(U.max(Vmax/A0))
    assert norm<r(".0161") and rho<1/R(200)
    coeff=(A0/25+1/A0)*(1+rho)/(1-rho)
    logerr=hi(coeff*norm)
    print('cut radius, location product, weighted radius, log mass',*[v.str(10) for v in (U,Vmax,norm,logerr)],flush=True)
    assert logerr<r('.0139')
    v=min(lo(sig[0]),-hi(sig[1])),hi(logerr.exp()-1),max(radius),min(cover)
    print('signed margin, relative mass, action radius, coverage',*[x.str(9) for x in v],flush=True)
    assert v[0]>r(".000164") and v[1]<r(".014") and v[2]<r(".185") and v[3]>r(".268")
    return v
