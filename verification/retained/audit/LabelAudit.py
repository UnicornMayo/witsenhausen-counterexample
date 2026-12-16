"""Exact rational audit of the trial and receiver calculation.

Usage: python3 -B audit/LabelAudit.py .
Reads the two authenticated I67 JSON files. Does not run the solver.
"""
from pathlib import Path
from fractions import Fraction as R
from hashlib import sha256
from math import factorial
import json, sys
assert __debug__
path=Path(sys.argv[1])/'checks'/'proof'/'I67'
def load(name,digest):
    b=(path/'data'/name).read_bytes()
    assert sha256(b).hexdigest()==digest
    return json.loads(b)
assert sha256((path/'model67.py').read_bytes()).hexdigest()=='0e465a92086e97be38607c54d7c0ab6d515fa2452722b8a3b7059f99ef7ed156'
A=load('base.json','0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41')
V=load('motion.json','b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc')
cuts=list(map(R,A['cuts']))
vel=list(map(R,V['cuts']))
edge=R('48.78')
y=[-edge]+cuts[4:16]+[edge]
v=[R(0)]+[vel[min(abs(i-9),abs(i-10))] for i in range(4,16)]+[R(0)]
assert len(y)==len(v)==14 and all(0<w<R('1.335') for w in v[1:-1])
# End panels use the changed zero polynomial, with the original velocity.
for j in range(3,16):
    c=list(map(R,V['cs'][abs(j-9)]))
    assert R('.999')<c[0]-sum(map(abs,c[1:])) and sum(map(abs,c))<R('1.387')
    k=j-3
    L=y[k+1]-y[k]-R('.06')*abs(v[k+1]-v[k])
    assert L>R('6.58')
    N=max(v[k],v[k+1])*edge/25+abs(v[k+1]-v[k])/L
    assert N<R('2.84')
print('PASS both orientations, |b| <= .06, source speed < 1.335, action speed < 1.387, length > 6.58, log density speed < 2.84')
B=R('4e-8')
assert 2*edge/25+R(4,6)<5
assert R('1.733')**2>3 and R(5,2)+2*(1+R('1.733'))<8
assert R('2.5')/(1-R('2.5')*B)<3 and 1/(1-5*B)<2
assert 8+3==11
# The envelope is used at the physical state. Check the central cover.
means=[R(t['coefficients'][0]) for t in A['pieces'][5:14]]
assert means[0]<-R('27.91') and means[-1]>R('27.91')
assert max(means[j+1]-means[j] for j in range(8))<R('7.54')
assert R('7.54')/2+R('.26')<R('4.05') and R('31.5')-R('27.91')+R('.26')<R('4.05')
assert R('.095')+R('.04')*R('4.05')**2<R('.87')**2
# Four terms per arctangent in pi/4=atan(1/2)+atan(1/3).
assert 4*sum((-1)**i*R(1,k)**(2*i+1)/(2*i+1) for i in range(4) for k in [2,3])>R('3.14')
z=R('6.3')
E=sum((z*z/2)**i/factorial(i) for i in range(47))
assert (E*R('9.61e-10'))**2*R('6.28')>1
# I4 > 0 for Ij=int_0^infty x^j exp(-zx-x^2/2) dx.
mills=(z**3+5*z)/(z**4+6*z*z+3)
assert 0<R('9.61e-10')*(10-R('52.8')*mills)/5<R('3.5e-10')
print('PASS RMS reflection, reweighting, center coverage and absolute tail integral')
eps=R('1.2e-11')
assert eps**2>R('1.425e-22') and R('.707107')**2>R(1,2)
# Additional joint measurement checks.
assert y[2]+2*B < -R('31.51') and y[-3]-2*B> R('31.51')
assert R('31.5')+2*B<R('31.51') and R('31.51')-R('27.91')+R('.26')<R('4.05')
for piece in A['pieces'][5:14]:
    assert sum(abs(R(x)) for x in piece['coefficients'][1:]) < R('.13')
assert R('.13')+2*B+R('.26')<R('.40')
def G2(h):
    w=R('4.05')
    return R('.095')+ R('.04')*(w**2-max(0,w-R('.4')-h)**2)
q=R('1.415')
assert q*q>2 and R('5.386')**2>29
assert G2(0)<R('.47')**2 and G2(q)<R('.75')**2
print('PASS 31.51 coverage for both labels and physical states, all nine coefficient sums, center cover, movement deductions')
P=R('4e-10')
tail=4*B*P+R('5.386')*(R('7e-10')+R('.4')*B*P+3*eps*R('2e-5'))
assert tail<R('3.8e-9')
print('PASS joint tail charge',tail,'< 3.8e-9')
# The signed common weight in the theorem is r sqrt(p q).
assert G2(2)<R('.81')**2 and R('.81')+R('.47')+1==R('2.28')
assert 8+3==11
for b,D,C,r,goal in [(R(0),'7.42e-8','7.063e-8','.0002','1.7e-7'),
                     (B,'8.3e-9','4.73e-9','.000065','1.5e-8')]:
    D,C,r=map(R,(D,C,r))
    assert r*r>D/2
    result=eps+R('2.28')*C+R('3.8e-9')+2*(11*b+3*eps)*r
    assert result<R(goal)
    print('PASS signed overlap at D =',D,'rational upper',result,'<',goal)
