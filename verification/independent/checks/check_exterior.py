"""Independent Arb calculation. Pass the certificate directory as argv[1].
Only reads raw JSON files. No certificate software or recorded results imported.
See the accompanying report for the analytic error bounds.
"""
from pathlib import Path
from fractions import Fraction as Q
import json, sys, math, bisect
from flint import arb as R, acb, ctx
assert __debug__
ctx.prec=160
pi=R.pi()
phi0=1/(2*pi).sqrt()
def normal(x): return phi0*(-x*x/2).exp()
def gamma(x): return normal(x/5)/5
def tail(x): return (x/R(50).sqrt()).erfc()/2
def sf(x): return tail(x*5)
def vec(s): return [R(z) for z in s.split()]
def show(*xs): print(*(z.str(17) if isinstance(z,R) else z for z in xs),flush=True)
a,t,ref,L0,U=vec(".04 48.78 44.608654 .16692231009554064768247581 .166922310095540647682618268095951")
L5,H5,L6,H,r=vec(".0313 .34 .0241 .325 .000000263")
data=Path(sys.argv[1])/'retained'
def get(p): return json.loads((data/p).read_text())
raw=get('checks/proof/I67/data/base.json')
vel=get('checks/proof/I67/data/motion.json')
trial=get('proof/Ordinary-lower/match/trial.json')
cuts=list(map(Q,raw['cuts']))
panels=[list(map(Q,c['coefficients'])) for c in raw['pieces']]
speed=list(map(Q,vel['cuts']))
cs=[list(map(Q,c)) for c in vel['cs']]
for j,row in enumerate(trial):
    assert cuts[j+10]==Q(row['r']) and Q(row['speed'])==speed[j]
    assert panels[9+j]==list(map(Q,row['c'])) and cs[j]==list(map(Q,row['v']))
assert all(cuts[i]==-cuts[19-i] for i in range(20))
assert all(x==(-1)**(k+1)*panels[18-i][k] for i in range(19) for k,x in enumerate(panels[i]))
assert all(abs(s)<Q('1.34') for s in speed[:6]) and min(speed[:6])>0
assert max(sum(map(abs,p)) for p in cs[:7])<Q('1.4')
def ball(q): return R(q.numerator)/q.denominator
def rule(n): return [R.legendre_p_root(n,k,weight=True) for k in range(n)]
# Source quadrature on the actual coordinate, including the restricted last panel.
# For radius 3, |x| < 60 and |Im x|<7. The original coordinate is in
# the ellipse (convex combination of the new coordinate and -1).
def profile(i):
    c=panels[i]
    assert sum(map(abs,c[1:]))<Q('.14') and sum(3**j*abs(v) for j,v in enumerate(c))<50
    l,f=map(ball,cuts[i:i+2])
    h=t if i==15 else f
    assert 0<l<h<49 and h-l<9
    if i==15: assert h<f
    mu=var=R(0)
    # Center around constant coefficient before summing.
    for z,w in rule(68):
        x=l+(h-l)*(1+z)/2
        v=2*(x-l)/(f-l)-1
        s=sum(ball(b)*v.legendre_p(j) for j,b in enumerate(c[1:],1))
        m=w*(h-l)*gamma(x)/2
        mu+=m*s
        var+=m*s*s
    err=R(0,R(12)*50000/3**136)
    mass=tail(l)-tail(h)
    avg=(mu+err)/mass
    ans=ball(c[0])+avg, ((var+err)/mass-avg**2).sqrt()
    show('group',i-9,'mean, variance',ans[0],ans[1]**2)
    return ans
p5,s5=profile(14)
p6,s6=profile(15)
show('q(t)',tail(t))
def measurements(row):
    E,T,A,B,v,W,nu=row
    b=(E/R('1.08459e-7')).sqrt()
    assert b<R('3.7e-8')
    show('phase bound',b)
    for i in [14,15]:
        x=ball(cuts[i])
        dx=b*ball(speed[i-10])
        jump=ball(sum((-1)**k*c for k,c in enumerate(panels[i]))-sum(panels[i-1]))-R('2.8')*b
        assert jump>7
        allowance=(E*gamma(x-dx)/(R('.0032')*jump)).sqrt()
        # monotonicity of gamma gives a direct distance test
        high=T if i==14 else B
        assert (high-x-dx)*gamma(high)>allowance
        if i==15: assert (x-dx-A)*gamma(x-dx)>allowance
        show('jump, rank bound, upper slack ratio',jump,allowance,(tail(x+dx)-tail(high))/allowance)
    D=49*R('1.34')*b/25
    delta=R('1.4')*b
    tol=delta+R('.14')*((2*D).exp()-1)
    m5=tail(T)-tail(A)
    m6=tail(B)-tail(t)
    err5=(4000*E/m5).sqrt()
    err6=(4000*E/m6).sqrt()
    low=((-D).exp()*s5-delta-err5)
    high=D.exp()*s5+delta+err5
    assert v<p5-tol-err5<p5+tol+err5<W
    assert low>0 and low**2>R('.00046') and high**2<R('.00048')
    assert abs(p6-ref)+tol<R('1e-6')
    if E<R('1e-24'): assert (D.exp()*s6+delta+err6)**2<nu
    assert tail(t)/m6<r
    show('fifth mean limits',p5-tol-err5,p5+tol+err5)
    show('fifth variances, centered sixth upper',low**2,high**2,(D.exp()*s6+delta+err6)**2)
    show('masses, suffix ratio',m5,m6,tail(t)/m6)
    return m6,m5/(tail(A)-tail(t))
# Integrate the overlap in log odds by a positive sum.
# y=d/2+(L+u)/d. A shifted contour at Im u=+-2.65 bounds the
# infinite trapezoid error by a multiple of the exact integral.
du=R(1)/2
height=R('2.65')
loss=2*((height/R('3.8'))**2/2).exp()/(height/2).cos()/((2*pi*height/du).exp()-1)
assert loss<R('4e-14')
kern=[du/(2*(du*j/2).cosh()) for j in range(121)]
def overlap(d,L):
    # Generate the two Gaussian sequences by ratios.
    h=du/d
    ratio=(-h*h).exp()
    root=L/d
    pos=neg=normal(root)
    inc=(-(h/2+root)*h).exp()
    dec=(-(h/2-root)*h).exp()
    total=pos*kern[0]
    for w in kern[1:]:
        pos*=inc
        neg*=dec
        total+=w*(pos+neg)
        inc*=ratio
        dec*=ratio
    return (d*(L/2-d*d/8).exp()*total/(1+loss)).lower()
# The selected support slope is only a suggestion. Once selected
# its intercept is rounded down in real ball arithmetic.
angles=[R(i)/200 for i in range(8,77)]
dist=[R(i)/100 for i in range(380,1201) if i%(
    20 if i<800 else 5 if i<870 else 1 if i<1100 else 10)==0]
def supports(logmass,nu):
    ell=logmass-nu/2
    assert ell>6*H
    vals=[overlap(d,ell) for d in dist]
    assert min(vals)>0
    assert vals[0]*(R('1.5')-H)**2/dist[0]**2>R('1.16')
    # Tangent of the geometric interpolant at the interval midpoint.
    endpoint=[]
    def tilt(x): return (H*(x/2+ell/x)).exp()
    for i,(x,y) in enumerate(zip(dist,dist[1:])):
        loss=nu*(nu/2).exp()*(H/2+(max(tilt(x).upper(),tilt(y).upper())-R('.96'))/H)/x
        assert 0<loss<1
        m=(1-loss)**2*(vals[i]*vals[i+1]).sqrt()
        s=(vals[i+1].log()-vals[i].log())/2
        endpoint.extend(((x,(m*(1-s)).lower()),(y,(m*(1+s)).lower())))
    endpoint.append((R(12),R(0)))
    return [min((v+d*k).lower() for d,v in endpoint) for k in angles]
rows=[vec(s) for s in ['1.425e-22 31.972106 40.3685 40.3748 35.89966 35.89985 .000532',
                        '2e-25 31.9720972 40.37154 40.37179 35.899749 35.899757 .00035']]
assert U-L0<rows[0][0]
assert R('.03854')*25/R('40.3597')<L6 and R('.03854')*(t-R('40.3597'))<H
assert R('.03866')*25/R('31.966')<L5 and R('.03866')*R('8.419')<H5
assert R('.367')*r<R('1e-7') and R('.000531')*(1+r)<rows[0][-1]
assert sf(R('1.9'))<R('.04')
def tables(stage):
    n=[20,40][stage]
    grid=[R(59)/5+R(i)/n for i in range(59*n//10+1)]
    beta=[supports(z,rows[stage][-1]) for z in grid]
    return [z.exp() for z in grid],beta
# Rigorous Gauss integration of both posterior moments and their derivatives.
# The complex square is used only for a Cauchy bound, not for the function values.
def near(row,odds,lo,hi):
    _,_,_,_,v0,v1,V=row
    z=R('.24')
    d=lo-v1
    e=hi-v0
    assert R('8.69')<d<e<R('8.73')
    def posterior(y):
        j=R('.00048')*R('.00024').exp()*(L5/2+((H5*(y+e)).exp()-1)/H5)
        c=d-j-V*(R('.2')-y)
        u=y+d
        low=1+R('.00023')*((1-(L5*u+R('.0005'))/3)*(u-R('.17'))**2-1)
        high=(1+r+V*y*y*(-L6*y).exp()/2)*(e*(y+e/2)).exp()/odds
        den=low+high
        if isinstance(y,acb): assert den.real>0
        p=c*low/den
        f=normal(y-z)*p
        return (f,(y-z)*f,p*f,(y-z)*p*f)
    vals=[R(0)]*4
    step=R(1)/50
    for j in range(130):
        mid=-7+(2*j+1)*step
        bound=posterior(acb(R(0,4*step)+mid,R(0,4*step)))
        for k,x in enumerate(bound):
            vals[k]+=R(0,step*4*abs(x).upper()/(4**24)*4/3)
        for u,w in gr:
            for k,x in enumerate(posterior(mid+u*step)):
                vals[k]+=step*w*x
    def D(x):
        h=R('5.5')
        M=((H*x).exp()-1)/H
        tailpos=((h*x).exp()-1)/x if x>0 else h
        return (V/2).exp()*(V*M+L6*(1+V*(M-x)/H)+r*(1+L6+(1+L6+h)*phi0*tailpos))-L6*sf(x-h)
    A0=(V/2).exp()*(V*L6/2+r)
    u=R('.65')
    assert u**2*sf(R('4.85'))+18*A0*sf(R('1.8'))<R('.000005')
    assert D(R('1.5'))<R('.003') and R('2.25')*sf(R(4))<R('.000072')
    m,dm,n,dn=vals
    # Coefficients of the lower bound in z.
    c0=n-z*dn-R('.000005')
    c1=2*(m-z*dm)+dn-2*D(R(0))
    c2=1+2*dm-2*(D(u)-D(R(0)))/u
    assert 0<c2<1 and c1<R('-.006')
    assert u**2-R('.006')*u-R('.000072')>c0+c1*u+c2*u*u
    assert 2*c2*(t-hi)+c1>0
    # Cost at x=t+s is A+B*s+C*s^2 after unconstrained minimization.
    h=t-hi
    return (c0+a*h*h-(c1-2*a*h)**2/(4*(a+c2)),a*(2*c2*h+c1)/(a+c2),a*c2/(a+c2))
gr=rule(12)
def plan(m,odds,row):
    knots=[R('44.594699')]+[ref+R(v)/10**6 for v in
           [-2000,-1000,-500,-200,-100,*range(0,401,20),500,600,800,1200,2000,4000]]+[R('44.625')]
    assert len(knots)==34
    for lo,hi in zip(knots,knots[1:]):
        assert hi>lo
        A,B,C=near(row,odds,lo,hi)
        h=R('49.84')-t
        assert A+B*h+C*h*h>R('1.02')
        penalty=m*max(R(0),(lo-ref-R('1e-6')).lower(),(ref-hi-R('1e-6')).lower())**2/4000
        debit=R('.38')*max(R(0),(ref-lo).upper())
        yield lo,hi,A,B,C,penalty,debit
def weight(l,h): return max(R('.06'),1-R('.21')*((l+h)/2-R('49.44')))
def cell(l,h):
    n=tail(l)-tail(h)
    assert n>0
    return (l,25*(gamma(l)-gamma(h))/n,n,weight(l,h))
def run(stage):
    row=rows[stage]
    m,odds=measurements(row)
    regions=list(plan(m,odds,row))
    logs,betas=tables(stage)
    # For speed, propose a slope by finding the peak of a concave array
    # in floating point. Its validity does not depend on optimal selection.
    floats=[[float(x) for x in line] for line in betas]
    aa=list(map(float,angles))
    def choose(ratio,left,x,cap):
        j=bisect.bisect_left(logs,ratio)
        assert 0<j<len(logs) and logs[j-1]<ratio<logs[j]
        t0=(ratio-logs[j-1])/(logs[j]-logs[j-1])
        f=float(t0)
        y=float(x-ref)
        def score(i):
            p=aa[i]
            return (1-f)*floats[j-1][i]+f*floats[j][i]-p*(y+6.25*p)
        l,h=0,len(aa)-1
        while l<h:
            mid=(l+h)//2
            if score(mid)>score(mid+1): h=mid
            else: l=mid+1
        best=R(0)
        for direction in (1,-1):
            i=l
            while 0<=i<len(aa):
                p=angles[i]
                offset=(1-t0)*betas[j-1][i]+t0*betas[j][i]-25*p*p/4
                if offset-p*(left-ref)<cap:
                    best=max(best,(offset-p*(x-ref)).lower())
                    break
                i+=direction
            if i==l: break
        return best
    grid=[R(1220+j)/25 for j in range(141)]
    cells=[cell(l,h) for l,h in zip(grid,grid[1:])]
    norm=[sum(w*n for _,_,n,w in cells[j:]) for j in range(141)]
    sub=[25,100][stage]
    best=None
    for case in range(26*sub+1):
        i,p=divmod(case,sub)
        last=i==26
        x=R(1220*sub+case)/(25*sub)
        h=x if last else x+R(1)/(25*sub)
        end=grid[i+1]
        w=weight(h,end)
        Z=w*(tail(x)-tail(end))+norm[i+1]
        assert Z>0
        cap=R('1.02' if last else '1.16')
        cross=choose(w*m/Z,x,h,cap) if not last else R(0)
        bridge_mass=tail(x)-tail(h) if not last else R(0)
        far=R(0)
        for l,mean,n,wn in ([cell(h,end)] if p+1<sub else [])+cells[i+1:]:
            far+=n*choose(wn*m/Z,l,mean,cap)
        # Integrate the near quadratic in x-t.
        z=x-t
        n=tail(t)-tail(x)
        first=25*(gamma(t)-gamma(x))-t*n
        second=25*(n-z*gamma(x))-t*first
        assert n>0 and first>0 and second>0
        for lo,hi,A,B,C,P,J in regions:
            near_cost=A*n+B*first+C*second
            bridge=bridge_mass*min((A+B*z+C*z*z).lower(),cross)
            amount=(2*(near_cost+P+bridge+far-J*tail(x))).lower()
            if best is None or amount<best[0]:
                best=(amount,x,lo,hi,near_cost,P,bridge,far,J*tail(x))
    value=best[0]
    show('minimum, subcell start, band',*best[:4])
    show('near, mean, bridge, far, debit per side',*best[4:])
    show('cases, bands',26*sub+1,len(regions))
    show('lower',(value+L0).str(44),'gap',U-L0-value)
    assert U-L0-value<R(['2e-25','9.21e-26'][stage])
    assert value>R(['1.42319569e-22','1.42366402285e-22'][stage])
    if stage: assert L0+value>R('.166922310095540647682618176')
    return value
if __name__=='__main__':
    for stage in range(2): run(stage)
    print('PASS conditional exterior check')
