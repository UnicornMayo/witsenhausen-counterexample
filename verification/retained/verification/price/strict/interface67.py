"""Single-phase interface and new post-comparison estimates."""
from model67 import *
ctx.prec=224
X,C=model()
Y,Z=full()
b=A('.000247')
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def g(x):return phi(x/5)/5
def q(x):return (x/(5*A(2).sqrt())).erfc()/2
def a(u):return A(u)
X=[P(x)(A(0,b)) for x in X]
fine=data('trial.json','5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67')
for j,row in enumerate(fine):
    assert Y[10+j]==R([rat(row['r']),rat(row['speed'])])
    z=C[j+6]
    v=row['v']+['0']*(19-len(row['v']))
    assert len(row['c'])==len(z)==19
    for x,t,r in zip(z,row['c'],v):assert x==R([rat(t),rat(r)])
def low(x):return x.lower()
def high(x):return x.upper()
def ret(x):return x.str(12)
def sides():
    # Either 8 or 10 ranks sign the phase. The other two use Cauchy.
    assert abs(X[11])>a('31.97') and abs(X[12])>a('40.37')
    w=A(C[11][0][0]-C[10][0][0]);assert 8<w<a('8.1')
    slope=sum(2*A(C[j+1][0][0]-C[j][0][0])*A(Y[j+4][1])*g(high(X[j+1])) for j in range(6,10))
    print('eight-cut derivative lower',ret(slope));assert slope>1
    missed=(2*g(low(X[11]))*w*w/a('.24')).sqrt()
    print('ten to eight signed constraint',ret(missed));assert missed<a('.00026')
    assert (2*g(a('31.97'))*a('8.1')**2/a('.24')).sqrt()<a('.00026')
    T=X[11];Rr=X[12]
    e=a('.0227');f=a('.016');end=a('48.78')
    e5=(q(low(T)-e)-q(low(T))+q(low(Rr)-f)-q(low(Rr)))/(q(high(T))-q(low(Rr)))
    e6=(q(low(Rr)-f)-q(low(Rr)))/(q(high(Rr))-q(end))
    md=[a('1.3e-6')*(g(low(h))/a('.24')).sqrt() for h in X[7:11]]
    md.append(q(low(T)-e)-q(low(T)))
    mix=[2*md[0]/(1-2*q(low(X[7])))]
    for j in range(4):mix.append((md[j]+md[j+1])/(q(high(X[7+j]))-q(low(X[8+j]))))
    print('inner mass changes',*[ret(z) for z in mix]);assert all(m<a('.004') for m in mix)
    print('last mass changes',ret(e5),ret(e6));assert e5<a('.032') and e6<a('.032')
    assert low(Rr)>a('40.37') and a('.0155')+b*A(Y[15][1])<f
    L=a('.03866')
    assert a('35.89')-L*25/a('31.964')>a('36.05')-a('.21')
    assert a('35.91')+a('.000046')+a('.34')<a('36.05')+a('.21')
    assert a('44.59095')-L*25/a('40.35')>a('44.76')-a('.21')
    assert a('44.62653')+L*(end-a('40.35'))<a('44.76')+a('.21')
    assert a('.16')+b<a('.21')
    lo=a('.16692231009554064768247581')
    hi=a('.166922310095540647682618268095951')
    E=a('1.425e-22')
    assert hi-lo<E
    alpha=a('.006')
    norm=(E/a('.00025')).sqrt();rank=(E/alpha).sqrt()
    u=(E/a('1.08458e-7')).sqrt()
    assert norm<a('7.55e-10') and u<a('3.63e-8') and rank<a('1.542e-10')
    print('rank, action, phase, distance to eight-cut zero at ten-cut zero',*[ret(s) for s in (rank,norm,u,missed*rank)])
    assert missed*rank<a('4.01e-14')
    for j,t in enumerate(X[7:13]):
        y=high(t);v=low(t)
        h=(g(v)/a('.24')).sqrt()*rank
        p=hi0=a('.05')
        for _ in range(6):
            p1=h/g(y+p)
            if p1<p:p=p1
        assert p<hi0
        print('physical-cut displacement',j,ret(p))
    for j in range(6,13):
        mass=a('.968')*(q(high(X[j]))-q(low(X[j+1])))
        assert mass>0
        print('rms on label',j-6,ret(norm/mass.sqrt()))
if __name__=='__main__':sides()
