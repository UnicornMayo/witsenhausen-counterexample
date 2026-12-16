"""Link each physical export separately to the two trial families in Supplement J.
The validity of physical enclosures and exclusions, the later switches,
the rank theorem and the analytic trial estimates are separate hypotheses.
"""
from ranks import *

def dec(a):
    if isinstance(a[0],int):
        assert len(a)==2 and a[0]<=a[1]
        return R(a[0]).union(R(a[1]))/10**9
    return [dec(t) for t in a]

def dens(x):
    return iv(density(mag(x)),density(lo(abs(x)).max(Z)))

def rel(x,y,w,t):
    # Shortest possible panel. Conditional density at the near end
    # increases when that panel moves outwards.
    H=lo(y)-hi(x)
    assert H>0
    def one(d,e):
        start=hi(d)
        return density(start)/mass(start,start+H)*e*((mag(d)+e)*e/25).exp()
    return hi(one(x,w)+one(-y,t))

def combine_wings(j,signs,relerr,extent,side,limit,frac,cap):
    x,w=side[1]
    y,t=side[0]
    relerr.append(rel(-x,y,w,t))
    sa,sb=lo(signs[0]),-hi(signs[1])
    mx=max(hi(e) for e in relerr)
    sup=max(hi(e) for e in extent)
    show('input row, signed margins, mass change, radius',j,sa,sb,mx,sup)
    if j!=-1: records.append((min(sa,sb),mx,sup))
    assert sa>limit and sb>limit and mx<frac and sup<cap

def panel(j,row):
    n,low,high,beta,raw=row
    assert n in {3,4}
    B=dec(beta)
    assert lo(B)<R(high)/10**6 and hi(B)>R(low)/10**6
    arm=r('.00096')
    t=B+pm(arm)
    assert r('.055')<t<r('3.38')
    F=oldT[5:10]
    ctr=oldT[46:91:9]
    assert len(raw)==2
    signs=[Z,Z]
    relerr=[];extent=[];side=[]
    for o,rec in zip((1,-1),dec(raw)):
        q0,qr,u0,ur,pr=rec[:5]
        k=n if o==1 else 4
        assert len(q0)==len(qr)==k and len(u0)==len(ur)==len(rec[10])==k+1 and len(pr)==2*k
        def mismatch(p,q,E,F):
            # Translate the entire trial polynomial to the box midpoint before enclosure.
            b=B.mid()
            shifted=F(P([o*b,o]))
            return (P([p+q*b,q])-shifted)(B-b)+E
        err=[mismatch(q0[i],qr[i],pr[i],F[i]) for i in range(k)]
        offset=[mismatch(u0[i],ur[i],pr[k+i-1] if i else Z,ctr[i]) for i in range(k+1)]
        disp=[v[0] for v in rec[10]]
        alpha=rec[15]
        z=o*t
        X=[p(z) for p in F]
        assert len(err)==(n if o==1 else 4)
        assert len(offset)==len(disp)==len(err)+1
        rad=[]
        for i,e in enumerate(err):
            der=F[i].derivative()(z)
            gap=(ctr[i+1]-ctr[i])(z)
            assert der>0 and gap>0
            rad.append(mag(e)+arm*mag(der))
            for k,sgn in enumerate((-1,1)):
                diff=e-o*sgn*arm*der
                signs[k]+=o*gap*diff*dens(X[i]+iv(Z,diff))
        rad+=[Z]*(5-len(rad))
        side.append((X[0],rad[0]))
        relerr.extend(rel(X[i],X[i+1],rad[i],rad[i+1]) for i in range(4))
        offs=[d+pm(arm*mag(ctr[i].derivative()(z))) for i,d in enumerate(offset)]
        extent.extend(mag(x) for x in offs)
        extent.extend(mag(x+d) for x,d in zip(offs,disp))
        if len(err)==4:
            assert (F[4]-ctr[4])(z)-offs[4]<alpha
            continue
        assert o==1 and t>r('.914')
        assert (r('4.004')+r('.05'))**2+r('.17')/r('.04')<r('4.004')**2+r('.21')/r('.04')
        assert r('-.05')<disp[3]<r('.26') and alpha>r('3.681')
        h=(F[3]-ctr[3])(z)-offs[3]
        d=(ctr[4]-ctr[3])(z)-offs[3]
        assert r('3.883')<h<r('4.004') and mag(d-r('7.70'))<r('.21')
        x,y=X[3:5]
        H=(F[3]-F[2])(z)
        assert r('25.232')<x<r('28.004') and (F[4]-F[3])(z)>6
        assert H>6 and mass(hi(x),lo(y))>r('8e-9')
        # The panel ends at the trial cut x, even when the actual arm ends sooner.
        assert rel(X[2],x,rad[2],Z)<r('.02')
        L=(r('.98')*(tail(lo(x)-lo(H))/tail(lo(x))-1)).log()
        U=(r('1.02')*(tail(hi(x)-hi(H))/tail(hi(x))-1)/(1-tail(lo(y))/tail(hi(x)))).log()
        assert L>r('6.638') and U<r('7.617')
        show('completed, log bounds, support, trace distance lower',j,lo(L),hi(U),disp[3],lo(alpha))
    combine_wings(j,signs,relerr,extent,side,r('.000432'),r('.01039'),r('.17967'))

def central(extra):
    B=pm(r('.057'));s=r('1.00493');arm=r('.00031')
    b=s*B+pm(arm)
    assert mag(b)<r('.060') and len(extra)==2
    signs=[Z,Z]
    assert all(c[1]>0 for c in right)
    assert all(C[i+1][0]>C[i][0] for i in range(5))
    floor=r('31.66')
    assert right[4](b)>floor
    debit=2*(C[5][0]-C[4][0])*tail(floor)
    assert debit<r('1.957e-9')
    relerr=[];extent=[];side=[]
    for o,row in zip((1,-1),dec(extra)):
        q0,qr,u0,ur,pr=row[:5]
        disp=[data[0] for data in row[10]]
        assert len(q0)==len(qr)==4 and len(u0)==len(ur)==len(disp)==5
        X=[x(o*b) for x in right]
        rad=[]
        for i in range(4):
            speed=right[i][1]
            gap=C[i+1][0]-C[i][0]
            assert speed>0 and gap>0
            err=q0[i]-right[i][0]+(qr[i]-o*s*speed)*B+pr[i]
            rad.append(mag(err)+speed*arm)
            for k,sgn in enumerate((-1,1)):
                diff=err-o*sgn*arm*speed
                signs[k]+=o*gap*diff*dens(X[i]+iv(Z,diff))
        assert floor<row[16]<r('32.52')
        assert r('3.946')<row[15]<r('4.62')
        assert r('-.030')<disp[4]<r('.24')
        rad.append(r('.0227')) # later fourth cut in the chosen phase
        side.append((X[0],rad[0]))
        relerr.extend(rel(X[i],X[i+1],rad[i],rad[i+1]) for i in range(4))
        assert row[10][4][1]<r('.000850')
        for i in range(5):
            off=u0[i]-C[i][0]+(ur[i]-o*s)*B+(pr[3+i] if i else Z)+pm(arm)
            extent.append(mag(off+disp[i]))
        slope=right[4][1]-r('.04701')
        mm=u0[4]-right[4][0]+r('4.14635629')+(ur[4]-o*s*slope)*B+pr[7]+pm(arm*slope)
        assert mag(mm)<r('.00265')
        show('fourth mean error',o,mag(mm))
    # The sign test does not use the later switch tolerances or the mass test.
    full=[signs[0]-debit,signs[1]+debit]
    show('full ten-cut margins before switch estimates, ray debit',lo(full[0]),-hi(full[1]),hi(debit))
    combine_wings(-1,full,relerr,extent,side,r('.00003512'),r('.003063'),r('.160'))

from prices import nine_price,complete,eleven_price
records=[]
for name in ['ranks.py','prices.py','join.py','basis.json','trial.json','cover62.log']:
    print(name,hashlib.sha256((root/name).read_bytes()).hexdigest())
v=(root/'cover62.log').read_bytes()
assert hashlib.sha256(v).hexdigest()==os.environ['ENTRY_EXPORT_SHA']
assert b'CLOSED physical rows before 7.25' in v and b"'raised': 0" in v
rows=[json.loads(x[4:]) for x in v.decode().splitlines() if x.startswith('ROW ')]
assert all(t[0] in (4,3) for t in rows)
if os.environ.get("SIGNALING_EXTENDED") == "0":
    # The joint enclosures and their completion cost are in two_boxes.py.
    # The one central calculation also requires the eleven-panel endpoint debit.
    cores = [raw for k,l,h,beta,raw in rows if (k,l,h)==(4,-57000,57000)]
    assert len(cores)==1 and cores[0] is not None
    central(cores[0])
    eleven_price()
    print("PASS central sign and eleven-panel debit")
    raise SystemExit(0)
core=None
for n,low,high in [(4,-162000,1650000),(3,-12000,3670000)]:
    active=leaves=0
    for j,(k,l,h,beta,raw) in enumerate(rows):
        if n!=k:continue
        assert low==l<h and (beta is None)==(raw is None)
        leaves+=1
        low=h
        if beta is None:continue
        active+=1
        b=[max(1000*l,beta[0]),min(1000*h,beta[1])]
        assert b[0]<=b[1]
        if k==4 and (l,h)==(-57000,57000):
            assert core is None
            core=raw
        else:
            panel(j,(n,l,h,b,raw))
    assert low==high and active>0
    print("COVER wing length, leaves, retained",n,leaves,active)
assert core is not None and len(records)>0
a,b,c=zip(*records)
show('Noncentral minimum sign and maximum mass, radius',min(a),max(b),max(c))
central(core)
nine_price()
complete()
eleven_price()
print('PASS physical export to first trial bounds, subject to analytic and physical hypotheses')
