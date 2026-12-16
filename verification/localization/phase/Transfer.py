"""Independent scalar audit of the G.1 trial match and short completion.

Use python3 -B Transfer.py /absolute/path/to/retained. Reads the two authenticated
trial files and does not import any manuscript programs. Uses exact fractions
except for Arb enclosures of Gaussian functions and exponential comparisons.
"""
import json, sys
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
import flint
from flint import arb as A,ctx
assert __debug__ and flint.__version__=='0.9.0'
ctx.prec=224
root=Path(sys.argv[1]).resolve()
def load(name,digest):
    raw=(root/name).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return json.loads(raw)
raw=load('verification/entry/price70/basis.json',
         '16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9')['coarse']
trial=load('proof/Ordinary-lower/match/trial.json',
           '5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67')
assert len(raw)==21 and all(len(row)==92 for row in raw) and len(trial)==6
def ball(x):
    if isinstance(x,A):return x
    x=F(x)
    return A(x.numerator)/x.denominator
def exp(x):return ball(x).exp()
def Q(x):return (ball(x)/A(2).sqrt()).erfc()/2
def q(x):return Q(ball(x)/5)
def gamma(x):return (-ball(x)**2/50).exp()/(50*A.pi()).sqrt()
def say(label,*items):
    print(label,*[x.str(14) if isinstance(x,A) else str(x) for x in items])

# Chebyshev data. Restrict just the affine part and use |T_k|<=1 for the tail.
rows=[[F(v,10**14) for v in row] for row in raw]
col=list(zip(*rows))
def dif(i,j):return [v-u for v,u in zip(col[i],col[j])]
def bounds(p,lo='-3.8',hi='3.8',pad=0):
    vals=[p[0]+p[1]*F(v)/F('3.8') for v in (lo,hi)]
    tail=sum(map(abs,p[2:]))+F(pad)
    return min(vals)-tail,max(vals)+tail
for k,row in enumerate(raw):
    assert all(row[9-i]==(-1)**(k+1)*row[i] for i in range(5))
    assert all(row[10+9*(8-i)+d]==(-1)**(k+d+1)*row[10+9*i+d]
               for i in range(9) for d in range(9))
width=min(bounds(dif(i+1,i))[0] for i in range(9))
step=[bounds(dif(19+9*i,10+9*i)) for i in range(8)]
radius=max(sum(sum(map(abs,col[j])) for j in range(11+9*i,19+9*i)) for i in range(9))
assert width>F('6.50') and radius<F('.124')
assert all(F('6.5')<l<h<F('8.2') for l,h in step)
say('Nine panels: minimum length, maximum action radius',width,radius)
for i,pad,upper in [(0,'.00421',True),(1,'.00855',False)]:
    p=col[5+i]
    vel=(p[1]-sum(k*k*abs(p[k]) for k in range(2,21)))/F('3.8')
    assert vel>1
    for sign in (1,-1):
        a,b=bounds(p,*(['0','3.8'] if sign==1 else ['-3.8','0']),pad=pad)
        if upper:assert max(abs(a),abs(b))<F('7.2' if sign==1 else '3.4')
        else:assert a>F('9.9' if sign==1 else '6')
    say('Nine-panel boundary speed lower bound',i,vel)
assert F('.057')-F('.006')>F('.05')
assert F('3.35')+F('.006')<F('3.38')
assert (F('1.65')-F('.006'))**2>F('2.7')
for p,low,high in [
    (col[8],26,'28.2'),(dif(8,7),7,'7.6'),(dif(9,8),6,'8.2'),
    (dif(82,8),0,'4.1'),(dif(8,73),3,'3.92'),(dif(82,73),'7.61','8.16')]:
    x,y=bounds(p,'1.64','3.38')
    assert F(low)<x<y<F(high)
    say('Short geometry',ball(x),ball(y))
# Eleven panels, including middle, in outward coordinates on either wing.
bmax=F('1.00493')*F('.057')+F('.00025')
assert bmax<F('.0576')<F('.060')
for i,d in enumerate(trial):
    u,v=F(d['r']),F(d['speed'])
    assert sum(abs(F(a))+F('.060')*abs(F(b))
               for a,b in zip(d['c'][1:],d['v'][1:]+['0']*19))<F('.21')
    if i<5:assert F('.060')*abs(F(d['v'][0])-1)<F('.012')
    if i<4:
        err=F((200,400,600,2300)[i],10**6)
        assert 1<v<F('1.153') and err+F('.00025')*v<F('.0026')
        if i==0:assert u+F('.0576')*v+err<F('3.4')
        if i==1:assert u-F('.0576')*v-err>F('9.9')
    if i==0:assert 2*u>F('6.5')
    else:
        assert u-F(trial[i-1]['r'])-F('.060')*abs(v-F(trial[i-1]['speed']))>F('6.5')
assert F('.16')+F('.012')<F('.21')
say('Eleven-panel absolute displacement bound',bmax)
for l,u,h,e0,e1,m,L,U in [
    ('.09','.051','.006','.00421','.00855','.00003105',
     gamma('7.2')+gamma('3.4'),gamma('9.9')+gamma(6)),
    ('.126','.024','.00025','.0002','.0004','.0000027',
     2*gamma('3.4'),2*gamma('9.9'))]:
    l,u,h,e0,e1,m=map(F,(l,u,h,e0,e1,m))
    assert L>ball(l) and U<ball(u) and e0<h<e1
    assert l*(h-e0)-u*(e1-h)==m>0
    say('Density lower and upper, certified signed margin',L,U,m)
# This verifies only the mass inequality, not future 11/13 endpoint hypotheses.
for x,d,k,logerr,masserr in [(20,'.036','.86','.031','.032'),
                            ('32.11','.018','1.32','.030','.031'),
                            (41,'.016','1.68','.030','.031')]:
    x=ball(x)
    rho=exp(-6*(x+3)/25)
    K=(x/25+1/x)*(1+rho)/(1-rho)
    assert K<ball(k) and ball(k)*ball(d)<ball(logerr)
    assert exp(logerr)-1<ball(masserr)
    say('Gaussian mass coefficient and log error',K,K*ball(d))

# Artificial stops and the ordinary completion at a fitted prefix.
assert F('4.40')*(1-F('.04330'))>F('4.209')>F('4.19')
assert F('4.96')-F('.196')>F('4.60')
assert q('20.90')/(q('15.78')-q('20.90'))<ball('.020')
assert q('27.66')/(q('20.98')-q('27.66'))<ball('.00117')
assert F('3.92')+F('.21')-F('3.68')<F('.5')
assert F('7.61')-F('.21')==F('7.4') and F('8.16')+F('.21')<F('8.4')
assert F('6.5')+F('7.61')-F('.21')>13 and F('8.2')*8+F('.21')<66
assert q('27.7')/q('28.2')<ball('1.8')
assert F('.25')*(F('1.8')-1)==F('.2')
assert F('0.5')+F(25,26)<F('1.5')
pad=4*F('.04')*F('.2')*(F('1.5')+F('.2'))
assert pad==F('.0544')
assert 23/F('28.2')>F('.8')
move=F('.04')*(F('4.1')**2-2*F('4.1')*F('.8')+2)
assert move==F('.49')
assert q('28.2')>ball('8e-9') and q(26)<ball('1e-7')
M=ball('1.032')*q('20.6')/q('28.2')
assert M<exp(8)
preceding=ball('8.4')**2*(exp(8)*Q('4.8')+Q('2.6'))
earlier=66**2*(Q(8)/ball('8e-9')+Q(5))
assert preceding<ball('.50') and earlier<ball('.002')
total=pad+move+F('.50')+F('.002')
assert total==F('1.0464')<F('1.05')
say('Tail Q(26/5), upper mass ratio, two overlap charges per tail mass',
    q(26),M,preceding,earlier)
say('Unsigned completion in units of the tail mass',ball(total))
# The tighter signed version in Localization 2.3.
assert min(F('3.68')-2*F('.21'),F('7.61')-F('4.1')-F('.21'))>F('3.25')
assert F('.81')*F('3.25')-(F('3.25')-F('1.5'))**2==-F('.43')
assert M<exp('7.82') and q('28.2')>ball('7e-9')
assert ball('8.4')**2*(exp('7.82')*Q('4.8')+Q('2.6'))<ball('.52')
assert 66**2*(Q(8)/ball('7e-9')+Q(5))<ball('.002')
assert F('.49')+F('.52')+F('.002')-F('.43')*F('.04')<1
# Conversion of the measured response and stipulated nine-panel chord.
assert F('1.032')/(4*F('.00075'))<345 and 1/(4*F('.008'))==F('31.25')
assert F('.088')-F('.008')==F('.08') and F('.001')-F('.00075')==F('.00025')
line=lambda x:F('5e-11')+F('3.98e-8')*(x-F('.05')**2)
assert line(F('3.38')**2)<F('4.56e-7')
assert line(F('2.7'))-F('1.05e-7')==F('2.4105e-9')>0
say('Short-chain net margin above the feasible upper bound',ball(line(F('2.7'))-F('1.05e-7')))
print('PASS ordinary-law match and completion arithmetic')


# Independent ordinary-law initial inputs.  Keep both fourth ends unresolved.
assert F('.01')*sum(F('.364')**j for j in range(5))/2 < F('.01')
assert F('4.40')+F(25)/F('20.90')+F('.17')/(F('.08')*F('2.85'))<F('6.35')
assert F('4.96')-(F('4.40')+F(25)/F('20.90'))>F('-.80')
# With given mean, previous offset and terminal offset, the odds are monotone
# by increasing hazard. The lower and upper edges give independent bounds.
u0,u1,h0,h1,z0,z1,zz,L=map(ball,('27.75','27.90','3.653','3.661','3.946','4.611','4.1464','9.0255'))
N=q(u0+z0)
ray=N/(q(u0-h0)-N)
assert ray<ball('.00017')
def odds(u,h,v):return (q(u-h)/q(u+v)).log()
oddslo=odds(u0,h0,zz)-L-(1+ray).log()
oddshi=odds(u1,h1,zz)-L
assert ball('-.028')<oddslo<oddshi<ball('.028')
assert ball('8.99')<odds(u0,h0,ball('4.15'))-(1+ray).log()
assert odds(u1,h1,ball('4.15'))<ball('9.07')
say('Initial ray ratio upper and centered log ratio bounds',ray,oddslo,oddshi)

# Extremize the endpoint price correction by exact rational vertex tests.
a,c,tau,zeta,pr=map(F,('.04','.08','.219','4.1464','.0185'))
zlo,zhi=map(F,('3.946','4.611'))
H0,H1,rho0,rho1,s0,s1,own=map(F,('.2152','.2164','.3586','.3605','.03112','.03212','.00042'))
Nmax,eps=F('.000087'),F('1e-7')
assert c*F('6.35')*F('.00017')+F('2e-7')<Nmax
assert H1*rho1+own+eps<F('.079')
assert zlo+(H0-Nmax)/c>0 and rho0>s1*(zhi+(H1+Nmax)/c)
def j(z,h,rho,v,err,s,n):
    return h*rho+v+err-pr+c*tau*(z-zeta)-a*s*(z+(h-n)/c)**2
bottom=min(j(z,H0,rho0,0,-eps,s1,-Nmax) for z in (zlo,zhi))
vertex=max(zlo,min(zhi,tau/s0-(H1-Nmax)/c))
top=j(vertex,H1,rho1,own,eps,s0,Nmax)
assert F('-.0017')<bottom<top<F('.0017')
assert F('.00824')<pr+bottom-c*tau*(zhi-zeta)
assert pr+top-c*tau*(zlo-zeta)<F('.025')
say('Initial price correction and clamped maximizing offset',ball(bottom),ball(top),ball(vertex))
print('PASS independent before-budget odds and price')

