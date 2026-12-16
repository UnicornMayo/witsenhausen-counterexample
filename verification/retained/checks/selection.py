"""Selection, frozen costs and common-noise output. Value and rank data from the article."""
from flint import arb as A,ctx
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('assertions required')
ctx.prec=200
def show(label,*values):print(label,*(x.str(14) for x in values))
def row(s):return tuple(map(A,s.split()))
a,sigma,L,U=row('.04 5 .16692231009554064768247581 .166922310095540647682618268095951')
Delta,lam,R=row('1.425e-22 1.08459e-7 7.044')
tau,delta=row('8e-13 1e-11')
assert U-L<Delta
assert sigma+(U/a).sqrt()<R
assert (Delta/lam).sqrt()<A('4e-8')
assert A('.97371')+A('.97320')<A('1.948') and 9+2*A('.42')<10
assert 100*Q('.16')==16 and 1/Q('.00025')==4000
assert Q('8e-13')/(2*Q('.04'))==Q('1e-11')
B=2*R/(a*sigma)
assert (Delta*B).sqrt()<A('1.01e-10')
F=A('1.948')**2/lam+16/(A('.08')*a*A('6.12'))+4000
K=B+F
crit=K*tau**2/4
show('reordering, group, total, threshold, local discrepancy', B,F,K,crit,(K*Delta).sqrt())
assert K<35003000 and crit>Delta and (35003000*Delta).sqrt()<A('7.063e-8')
local=A('7.063e-8')

# Recovery of centers and all eight moving jumps.
from pathlib import Path
import json
root=Path(__file__).resolve().parents[1]
def read(name): return json.loads((root/'checks/proof/I67/data'/name).read_text())
trial=read('base.json')
motion=read('motion.json')
cuts=list(map(Q,trial['cuts']))
vel=list(map(Q,motion['cuts']))
m=[Q(p['coefficients'][0]) for p in trial['pieces']]
assert Q('27.91')<m[13]<Q('27.92') and cuts[14]>Q('31.9')
Kperp=B+4000+16/(A('.08')*a*A('6.12'))
assert Kperp<4888 and Kperp*tau**2/4>Delta
d=A('8.346e-10')
assert (4888*Delta).sqrt()<d
assert 2*d/A('.01')+A('.0002')<A('.001')
assert 2*d/A('1.35e-8')+A('.0002')<A('.22')
assert (U/a-A('3.30')+A('.001'))/A('.95')<A('.93')
assert Q('.93')+Q('1.13')+Q('.22')==Q('2.28')<Q('1.51')**2
assert Q('2.28')*Q('.04')<Q('.095')
assert (1+A('.08')/A('.731'))*(A('.05')+d/A('8e-9'))<A('.26')
assert Q('6.56')-2*Q('.26')>6 and Q('7.54')+2*Q('.26')<Q('8.1')
# Two stationary actions. Scalar consequences of the Appendix D bounds.
from math import factorial
def short_contacts():
    a,D=Q('.04'),Q('8.1')
    p = Q(".095")
    def upper(t): return p+a*t*(D-t)
    x,y,z = map(Q,(".5",".9","1.5"))
    assert p+upper(2) == Q(".678") < Q(".696")
    assert p+upper(Q("3.2")) == Q(".8172") < Q(".82")
    assert Q("1.972")-Q(".36")*Q("3.2") == Q(".82")
    assert Q("3.944")-Q(".36")*D > 3*p+a*D*D/4
    assert 3*y*y < (Q("3.14")/2)**2
    assert a*Q("2.7")**2 > p
    lower = (Q("1.031")-3*p)*(x-x**3/2)
    assert lower > Q(".32") > a*(D-x)+p/(D-x)
    def cosU(t): return sum((-1)**k*t**(2*k)/factorial(2*k) for k in range(5))
    assert cosU(2*y)<-Q(".22") and cosU(2*z)<-Q(".97")
    assert -4*(Q(".31")-p)*Q(".22")+2*a<0
    for t,k in [(y,Q(".22")),(z,Q(".97"))]:
        margin = Q(".31")+(Q(".31")-p)*k-upper(t)
        assert margin>0
        print("cosine comparison at",t,"margin at least",margin)
    assert upper(x)<Q(".25")
    assert 2*a/(2*a+Q("1.031")-3*Q(".25")) < Q(".222")
    print("PASS exact scalar checks for center recovery and two low stationary actions")
short_contacts()
def phi(t):return (-t*t/2).exp()/(2*A.pi()).sqrt()
def gamma(x):return phi(A(str(x))/5)/5
phase=charge=A(0)
for i in range(4):
    k=10+i
    assert m[k-1]+Q('.27')<cuts[k]<m[k]-Q('.27') and 0<vel[i]<2
    x=A(cuts[k].numerator)/cuts[k].denominator
    v=A(vel[i].numerator)/vel[i].denominator
    low=phi((x+A('.01'))/5)/5
    high=phi((x-A('.01'))/5)/5
    h=A('4e-8')*v*high+A('3e-10')
    assert 3*h/low<A('.002')
    phase+=2*A('6.12')*low*v
    charge+=16*A('.222')*h*h/low
    show('positive cut, speed, lower density, half mass, triple radius',x,v,low,h,3*h/low)
loss=A('1.02e-10')
assert phase>A('.934') and charge<A('6e-13')
assert charge+A('1.01e-10')<loss
assert A('6.12')*A('3e-10')>d+loss
assert (A('6e-13')+A('2.02e-10'))/5 < A('4.06e-11')
assert A('6.12')*A('4.06e-11')/A('.934') < A('2.67e-10')
aligned=d+A('1.948')/A('.934')*(d+loss)
assert aligned<A('2.79e-9')
assert phi(A(1))/25<A('.01')
assert 2*342*Q(2,3)+153*Q('.15')*Q(2,3)**2+Q('.15')*Q(8,9)<467
assert 8*Q('6.12')*Q('.02')<1 and 250*tau<lam
show('transverse coefficient, trial mixture, guard cost, aggregate velocity, one phase', Kperp,(Kperp*Delta).sqrt(),charge,phase,aligned)
p=(A('6.3')/A(2).sqrt()).erfc()
moment=10*phi(A('6.3'))
outside=2*(moment-A('26.4')*p+(p*Delta/a).sqrt())
assert outside<A('3.5e-9') and local+outside<A('7.42e-8')
assert gamma(31.5)<A('2e-10')
extra=A('4e-8')*(2*p+12*9*2*A('2e-10'))
assert extra<A('2e-15')
assert A('2.79e-9')+A('3.5e-9')+extra<A('6.30e-9')
show('probability, first moment, tail, global zero phase, extra phase, global aligned',p,moment,outside,local+outside,extra,aligned+outside+extra)
assert 4*phi(A(1))<1 and (2/A.pi()).sqrt()<A('.8')
assert A(30).sqrt()<A('5.48') and A(15).exp()>20**5
each=(2+A('.8')*A('5.48'))*A('7.6e-8')+A('.8')/30/20**5
assert each<A('4.94e-7')
show('unrestricted posterior modulus at 7.6e-8',2*each)
assert 2*each<A('9.88e-7')
# End panel speeds and the observed quadratic estimate.
assert all(sum(abs(Q(y)) for y in row)<2 for row in motion['cs'][:7])
assert all(0<y<2 for y in vel[:6])
assert A('1.02e-10')/Delta.sqrt()<A('8.55')
assert lam.sqrt()<A('.00033') and A('1e-7')/lam<A('.923')
assert Kperp.sqrt()<A('122.33')
assert (1+A('1.948')/A('.934'))*A('122.33')<380
assert (1+A('1.948')/A('.934'))*A('8.55')<28
assert A('.00033')*A('122.33')/A('.934')<A('.044')
assert A('.00033')*A('8.55')/A('.934')<A('.004')
coef=A('.923')*A('1.048')
coefx=coef*A('.044')+450*A(380)/200000
fixed=450*A('11.2')/200000+coef*A('.004')
assert coefx<coef and coef+fixed<1
show('joint quadratic upper',coef+fixed)
print('PASS one observed displacement and both rank readings')


# Overlap of the two experiments. Map panel labels affinely in source length.
q0=[Q('-48.78')]+cuts[4:16]+[Q('48.78')]
assert len(q0)==14 and min(b-a for a,b in zip(q0,q0[1:]))>6+Q('4')*Q('4e-8')
assert Q(2)*Q('48.78')/25+Q(4,6)<5
assert Q('31.51')-(Q('27.91')-Q('.26'))<Q('4.05')
assert Q('7.54')/2+Q('.26')<Q('4.05')
assert cuts[14]-2*Q('4e-8')>Q('31.51')
assert all(sum(abs(Q(z)) for z in t['coefficients'][1:])<Q('.13') for t in trial['pieces'][5:14])
assert Q('.13')+2*Q('4e-8')+Q('.26')<Q('.40')
def envelope_squared(d):
    return Q('.095')+Q('.04')*(Q('4.05')**2-max(0,Q('4.05')-Q('.40')-d)**2)
assert envelope_squared(0)<Q('.47')**2 and envelope_squared(2)<Q('.81')**2
assert Q('.47')+Q('.81')+1==Q('2.28')
assert (moment-A('26.4')*p)/5<A('3.5e-10') and p<A('4e-10')
assert 2*(1+A(3).sqrt())+A('2.5')<8
assert A('2.5')*A('1e-7').exp()<3 and A('2e-7').exp()<2
assert 8+3==11
cap=A('4e-8')
tail=4*cap*p+A(29).sqrt()*(A('7e-10')+A('.4')*cap*p+3*Delta.sqrt()*p.sqrt())
assert tail<A('3.8e-9')
show('joint tail contribution',tail)
for ds,cs,bs,rad,goal in [('7.42e-8','7.063e-8','0','.0002','1.7e-7'),('6.30e-9','2.79e-9','4e-8','.000065','1.03e-8')]:
    D,DC,b=map(A,(ds,cs,bs))
    assert (D/2).sqrt()<A(rad)
    bound=Delta.sqrt()+A('2.28')*DC+A('3.8e-9')+2*(11*b+3*Delta.sqrt())*A(rad)
    show('phase, whole signal, core signal, signed overlap bound',b,D,DC,bound)
    assert bound<A(goal)
print('PASS selection, recovery, joint bound, global and common-noise stability')
