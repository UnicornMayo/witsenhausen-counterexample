"""One full ten-cut phase. The .0165 cut estimate enters only in transfer()."""
from ranks import *

def affine():
    central=[]
    B=pm('.057')
    D0=N0=r(0)
    arm=r('.00031')
    bb=s*B+pm(arm)
    assert ab(bb)<r('.060')
    sig=[r(0),r(0)];width=[]
    for o,row in zip((1,-1),mu(data["central"])):
        q0,qr,u0,ur,pr,d,kap,L,x,u,m,col,rfree,rswitch,e4upper,alpha,end=row
        D=o*B;z=o*bb
        X=[t(z) for t in A]
        errs=[]
        for j in range(4):
            t=q0[j]-A[j][0]+(qr[j]-o*s*A[j][1])*B+pr[j]
            errs.append(ab(t)+A[j][1]*arm)
            N0+=(c[j+1]-c[j])*gg(X[j]+pm(errs[-1]))
            D0+=(c[j+1]-c[j])*gg(X[j])*A[j][1]
            for k,sg in enumerate((-1,1)):
                e=t-A[j][1]*o*sg*arm
                sig[k]+=o*(c[j+1]-c[j])*e*gg(X[j]+h(0,e))
        central.append((X,errs))
        l=Poly([q0[-1],o*qr[-1]])
        ml=masslog(l,D,pr[3],arm,'.0002')
        mm=u0[-1]-A[4][0]+r("4.14635629")+(o*ur[-1]-s*(A[4][1]-r(".04701")))*D+pr[7]+pm(arm*(A[4][1]-r('.04701')))
        assert m[4][0]>r('-.030') and m[4][0]<r('.24') and m[4][1]<r('.0009')
        assert all(side[10][4][3][1]<=8000 for side in data['central'])
        # Entry has independently proved q(T)/M < .00017
        for j in range(5):
            t=u0[j]-c[j]+(o*ur[j]-s)*D+(pr[3+j] if j else 0)+pm(arm)
            width.append(ab(t+m[j][0]))
            aa,bb1,vv=[(120,120,46),(90,155,41),(65,185,29),(50,210,18),(40,250,10)][j]
            assert m[j][0]>-R(aa)/1000 and m[j][0]<R(bb1)/1000 and m[j][1]<R(vv)/10**4
            if j<4:
                a0,a1=[(6530,6545),(6710,6730),(7040,7070),(7500,7530)][j]
                l0,l1=[(70,80),(227,237),(406,418),(624,638)][j]
                assert d[j]>R(a0)/1000 and d[j]<R(a1)/1000 and L[j]>R(l0)/100 and L[j]<R(l1)/100
        bounds("affine last errors",o,mm,ml)
        assert ab(mm)<r('.00265') and ab(ml)<r('.00324')
        def val(i,z,u):
            return sum((r(t)+(r(a["derivatives"][i][k])*z if k<len(a["derivatives"][i]) else r(0)))*u**k for k,t in enumerate(a["actions"][i]))
        for j in range(5):
            assert val(j+1,z,-1)-val(j,z,1)>6
    assert len(c)==6 and len(A)==6 and all(f[1]>0 for f in A) and all(x<y for x,y in zip(c,c[1:]))
    D=c[5]-c[4]
    assert A[4](bb)>r('31.66')
    delayed=2*D*q(r('31.66'))
    assert delayed<r('1.957e-9')
    assert sig[0]>r('3.3e-5') and sig[1]<r('-3.3e-5') and D0>r('.998')
    show("full bracket",lo(sig[0]-delayed),-hi(sig[1]+delayed),hi(delayed),max(hi(t) for t in width))
    assert sig[0]-delayed>r("3.51e-5") and -sig[1]-delayed>r("3.51e-5")
    assert max(hi(t) for t in width)<r('.160')
    print("PASS ten signed cuts before the switch comparison")
    return central

def transfer(central):
    # Conditional on the broad implicit switch comparison for this very phase.
    mass=[];ctr=[]
    for X,errs in central:
        ctr.append((X[0],errs[0]))
        errs=errs+[r(".0165")]
        for j in range(4):
            mass.append(rel(X[j],X[j+1],errs[j],errs[j+1]))
    mass.append(rel(-ctr[1][0],ctr[0][0],ctr[1][1],ctr[0][1]))
    show("inner mass maximum at conditional broad transfer",max(hi(t) for t in mass))
    assert max(hi(t) for t in mass)<r(".003063")
    print("PASS inner transfer conditional on both departures within .0165")
if __name__=='__main__':transfer(affine())
