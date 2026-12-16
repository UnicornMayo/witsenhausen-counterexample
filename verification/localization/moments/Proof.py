"""Private G.1 profile audit. python3 -B Proof.py [manuscript root]."""
import os, sys, io, runpy, tempfile, contextlib
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import flint
from flint import arb as A, ctx

assert __debug__ and flint.__version__ == "0.9.0"
HOME = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1] if len(sys.argv)>1 else HOME.parent/"base").resolve()
ctx.prec = 280

def r(x):
    return x if isinstance(x,A) else A(str(x))
def phi(z):
    return (-z*z/2).exp()/(2*A.pi()).sqrt()
def tail(z):
    return (z/A(2).sqrt()).erfc()/2
def q(z):
    return tail(z/5)
def show(text, *values):
    print(text, *(v.str(12) if isinstance(v,A) else str(v) for v in values),flush=True)

def initial():
    # Exact distance arithmetic for the shifted short extension.
    delta=Q('1e-11')
    assert Q('7.35')+Q('.161')+Q('.167') < Q('7.68')
    assert Q('6.02')-Q('.161')-Q('.167') > Q('5.69')
    assert Q('.039609')*(Q('3.876')+Q('4.40')) < Q('.328')
    assert Q('.039609')*Q('3.876') < Q('.154')
    assert Q('8.60')+Q('.175')+Q('.196') < Q('8.98')
    assert Q('23.654')-delta>Q('15.35') and Q('27.276')+delta<Q('27.66')
    assert Q('26.254')-Q('.196')>Q('17.85') and Q('31.476')+Q('.196')<Q('32.06')
    assert Q('.04330')*Q('4.4')+Q('4.209')+delta < Q('4.4')
    assert Q('.17')+Q('.04')*Q('.04330')*Q('4.61')**2+Q('2e-10') < Q('.21')
    assert Q('.21')+Q('.00008') < Q('.211')
    assert Q('.08')*max(Q('.00117')*Q('5.60'),Q('.020')*Q('.8'))<Q('.0031')
    assert Q('.08')*Q('.020')*Q('6.35')<Q('.0144')
    assert Q('.08')*Q('4.81')+Q('.0144')+Q('.00018') < 1
    # Error curvature and slope
    E = r('.17')+r('.04')*r('.039675')*r('4.40')**2
    d,e,B,U,h = map(r,('2.85','3.05','.635','2.70','.348'))
    assert (2*E).sqrt()<B
    assert (d+U)**2 > (d+h)**2-2*r('.00005').log() and U>h
    assert (e*e-d*d)*(2*e+U+B)<4*e
    def I(t,k):
        J=[tail(t),phi(t)]
        for j in range(2,k+3):
            J.append((j-1)*J[j-2]+t**(j-1)*J[1])
        return 2*(J[k+2]-t*t*J[k])
    bound=2+(d*d-1)*E+B*B*I(d,0)+4*I(e,2)+4*U*I(e,1)+U*U*I(e,0)
    slope=r('.08')/(r('.08')+bound)
    assert bound<r('3.84957415') and slope>r('.02035844')
    show('PASS curvature, lower slope',bound,slope)
    # Power-series remainder, B truncation and conditional Lipschitz estimate.
    K0=r('.01')-2*r('8e-9').log()
    assert K0<38 and 2*K0*r('1.27')+3<100
    assert r(2)+r(200).sqrt()+r('.08')<100
    H=r('.364')
    remainder=(r(100)*7/720/(1-8*H**2/49)).sqrt()
    clip=(1-H**5)/(1-H)*r('.005')
    assert remainder<r('.997') and clip<r('.007812')
    assert r('.04330')*r('9.02')<r('.391')
    assert 4*(r('.01')**3+3*r('.01')**2+r('.391')*r('.01'))<r('.017')
    w=list(map(Q,['1','.4','.17','.05']))
    rows=['0 .5 .5 .5','.02 0 1 1.25','.0303 0 0 1.5','.017 0 0 0']
    norm=max(sum(a*b for a,b in zip(map(Q,row.split()),w))/v for row,v in zip(rows,w))
    assert norm==Q('.63125')<Q(2,3)
    show('PASS remainder, |B|, conditional norm',remainder,clip,norm)
    # Independent centered Gaussian moment recursion rather than the raw
    # moments and binomial shift in entry.source.
    def panel(x,D):
        m=q(x)-q(x+D)
        l=phi(x/5)/(5*m)
        right=phi((x+D)/5)/(5*m)
        mu=25*(l-right)
        M=[r(1),r(0)]
        for j in range(1,4):
            M.append(25*(j*M[j-1]+l*(x-mu)**j-right*(x+D-mu)**j)-mu*M[j])
        return M[2],M[4]
    rows=['-4.385 .96 .00910 .000900 .000164','-.96 7.54 .00859 .000887 .000162',
          '5.20 15 .00606 .000729 .000125','10.25 19.35 .004024 .000496 .0000772',
          '15.35 27.66 .003008 .000380 .000057','9.53 19.35 .00428 .000530 .000084']
    for i,row in enumerate(rows):
        a,b,v,t,f=map(r,row.split())
        if i:a-=r('1e-9')
        b+=r('1e-9')
        d,L=map(r,('9.02','.04240') if i==4 else ('8.77','.039675'))
        if i: assert a+d/2>0
        delta=(b-a)/3
        V=panel(a,d)[0]
        raw=max(panel(a+j*delta,d)[1].upper() for j in range(4))
        scale=1-V*delta**2/1000
        assert 0<scale<1
        var=L**2*(V+r('5e-10'))
        fourth=L**4*(raw/scale+r('9e-8'))
        w0=var.min((fourth/3).sqrt())
        third=(w0*(fourth-w0**2)).sqrt()
        assert var<v and third<t and fourth<f and v<r('.00942')
        assert (r('.04330') if i==4 else L)**2*(V+r('5e-10'))<r('.01')
        if i!=4:assert v*v*(v+H*H).exp()<r('.000122')
        show('PASS caps',i,var,third,fourth)

def independent_panel(x,h):
    # Raw standardized moments, followed by a binomial shift.
    from math import comb
    a,b=x/5,(x+h)/5
    left,right=phi(a),phi(b)
    I=[tail(a)-tail(b),left-right]
    for j in range(2,7):
        I.append((j-1)*I[j-2]+a**(j-1)*left-b**(j-1)*right)
    mu=5*I[1]/I[0]
    def center(j):
        return sum(comb(j,k)*5**k*(-mu)**(j-k)*I[k] for k in range(j+1))/I[0]
    return [mu-x,x+h-mu,center(2),center(3),center(4),center(6)]

def independent_balance(X,L,m,D):
    # Separate arithmetic for the same identities. Use coefficient
    # convolution, explicit powers and the uncompleted gain formula.
    left,right,v,t,f,k=X
    K=D[1]
    s=r('.08')/K
    def ball(x):return A(0,r(x).upper())
    a=[r(0),r(1)]+[z/K for z in D[2:]]
    powers=[[r(1)]]
    for j in range(4):
        z=[r(0)]*(len(powers[-1])+6)
        for i,b in enumerate(powers[-1]):
            for l,h in enumerate(a):z[i+l]+=b*h
        powers.append(z)
    Y=m[0]
    U=[r(1),r(0),*m[1:5],r(0).union(m[5])]
    def C(j):
        z=powers[j]
        rem=sum(z[l]*(Y**(l-6)) for l in range(6,len(z)))
        return sum(z[l]*U[l] for l in range(j+1,6))+rem*U[6]
    b=C(1).intersection(ball('.01'))
    for rep in range(3):
        U[4]=U[4].intersection(b**4+6*b*b*s*s*v+4*b*s**3*t+s**4*f-C(4))
        U[3]=U[3].intersection(b**3+3*b*s*s*v+s**3*t-C(3))
        U[2]=U[2].intersection(b*b+s*s*v-C(2))
        U[4]=U[4].intersection((U[2].lower().max(r(0))**2).union(m[3].upper()))
        U[5]=U[5].intersection(Y*U[4]).intersection(ball((U[4].upper()*m[5].upper()).sqrt()))
        b=b.intersection(C(1))
    traces=[]
    gains=[]
    for o,h in [(-1,left),(1,right)]:
        A0=r('.08')+o*K*b/h
        z=r(0).union(L.upper().min(r('.364')/h.lower()))
        for rep in range(3):
            x=Y.intersection(o*h*z)
            den=sum(D[j]*x**(j-1) for j in range(1,7))
            assert den>0
            z=z.intersection(A0/den)
        x=Y.intersection(o*h*z)
        gain=A0*z-z**2*sum(D[j]*x**(j-1)/(j+1) for j in range(1,7))
        traces.append(x)
        gains.append((25*gain+ball('1e-10')).intersection(L))
    Y=Y.intersection(traces[0].union(traces[1]))
    floor=1-sum(abs(a[j]).upper()*abs(Y).upper()**(j-1) for j in range(2,7))
    assert floor>0
    upper=m[5].upper().min((((abs(b).upper()+s*k.root(6))/floor)**6).upper())
    U[5]=U[5].intersection(Y*U[4]).intersection(ball((U[4].upper()*upper).sqrt()))
    return [Y,*U[2:6],*gains]

def audit(box):
    # Execute authenticated, shifted and phase-adjusted files, instrumented at
    # run time only. No changes to any of the files are made by this function.
    gl=box['main'].__globals__
    orig=gl['balance']
    store=gl['store_traces']
    pr=gl['profile'].__globals__
    old_xdata=pr['xdata']
    panels=[]
    def xdata(x,L):
        answer=old_xdata(x,L)
        for v in [x.lower(),x.mid(),x.upper()]:
            for h in [L.lower(),L.mid(),L.upper()]:
                actual=independent_panel(v,h)
                assert all(a.contains(b) for a,b in zip(answer[:5],actual[:5]))
                assert answer[5]>actual[5]
        panels.append(1)
        return answer
    pr['xdata']=xdata
    rec=[]
    stores=[]
    def instrument(X,L,m,D):
        assert ctx.prec==192
        left,right,v,t,f,k=X
        assert left>r('.5') and right>r('.5')
        assert v>0 and f>0 and k>0
        K=D[1]
        p=[x/K for x in D[2:]]
        s=r('.08')/K
        assert s*s*v<r('.01')
        # Independently enclose H(y)/y and the trace denominator on
        # the input support without dependence on the final refinements.
        h=abs(m[0]).upper()
        lower=1-sum(abs(x).upper()*h**j for j,x in enumerate(p,1))
        assert lower>0
        out,gain=orig(X,L,m,D)
        second=independent_balance(X,L,m,D)
        assert all(z.overlaps(w) for z,w in zip(second,out[:5]+list(gain),strict=True))
        assert all(x.is_finite() for x in out+list(gain))
        assert all(x.overlaps(y) for x,y in zip(out[:5],m[:5]))
        assert out[1].lower()>0 and out[3].lower()>0 and out[5]>0
        rec.append([K.lower(),K.upper(),max(abs(x).upper() for x in p),lower.lower(),
                    h,out[1].lower(),out[1].upper(),out[5].upper(),(s*s*v).upper(),
                    min(left.lower(),right.lower())])
        return out,gain
    def stored(A,old):
        Y=store(A,old)
        assert len(Y)==A.S[0].n+5
        assert all(x[1]<r('.01') and x[-1]>0 and abs(x[0])<r('.365') for x in Y)
        stores.append((len(Y),old is not None))
        return Y
    gl['balance']=instrument
    gl['store_traces']=stored
    result=io.StringIO()
    try:
        with contextlib.redirect_stdout(result):gl['main']()
    finally:
        raw=result.getvalue()
        if len(rec)!=61: print(raw[-1300:])
    assert len(rec)==61 and stores==[(n,i>0) for n,h in [(9,3),(8,3),(9,4)] for i in range(h)]
    assert len(panels)==87
    print('PASS independent panel checks at',len(panels)*9,'points and moment/gain interval agreement for',len(rec),'updates')
    for z in rec:
        assert z[0]>r('2.19386') and z[1]<r('2.75118') and z[2]<r('.45491')
        assert z[3]>r('.84695') and z[4]<r('.32508')
        assert z[5]>r('.0005988') and z[6]<r('.004724') and z[7]<r('8.544e-7')
        assert z[8]<r('.004707') and z[9]>r('.89249')
    print('PASS authenticated patched profile replay,',len(rec),'branch calls,',len(stores),'stages')
    for label,f,X in zip('K_min K_max p_max H_over_y_min h_max v_min v_max M6_max s2V_max distance_min'.split(),
                          [min,max,max,min,max,min,max,max,max,min],zip(*rec)):
        show(label,f(X))
    for line in raw.splitlines():
        if 'PASS nine panels' in line or 'PASS central max' in line or 'motion, product' in line:
            print(line)

def replay():
    driver=runpy.run_path(str(ROOT/'verification/Phase.py'))
    data=driver['inputs'](ROOT)
    shifted=runpy.run_path(str(ROOT/'checks/shifted.py'))
    with contextlib.redirect_stdout(io.StringIO()):shifted['elementary']()
    changes=shifted['patch']
    assert set(changes)==set(shifted['pinned']) and len(changes)==5
    with tempfile.TemporaryDirectory(dir=HOME,prefix='profile-') as td:
        scratch=Path(td)
        manifest=[]
        for name,raw in data.items():
            if name in changes:
                assert sha256(raw).hexdigest()==shifted['pinned'][name]
                text=raw.decode()
                for old,new in changes[name]:text=driver['replace_once'](text,old,new)
                raw=text.encode()
            if name==driver['BOXES']:
                raw=driver['prepare'](raw.decode()).encode()
            dest=scratch/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(raw)
            manifest.append(sha256(raw).hexdigest()+'  '+name+'\n')
        (scratch/driver['MANIFEST']).write_text(''.join(manifest))
        os.environ['SIGNALING_ROOT']=str(scratch/'checks')
        for name in ('verification/entry/H63/early63/geometry.py',
                     'verification/entry/L63/physical/entrance61.py',
                     'verification/entry/L63/ray_rational.py'):
            with contextlib.redirect_stdout(io.StringIO()):
                runpy.run_path(str(scratch/name),run_name='__main__')
            print('PASS',name)
        ctx.prec=192
        audit(runpy.run_path(str(scratch/driver['BOXES'])))
        # Run the initial compact comparison too, including the enlarged
        # source rows. Phase itself calls entry.source only.
        import entry
        assert ctx.prec==192
        entry.verify()

if __name__=='__main__':
    initial()
    replay()
