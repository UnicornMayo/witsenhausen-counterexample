"""Check of the joins for the measured population with rational arithmetic. Run python3 joins.py.
The only inputs are the supplied trial files.
All printed floats are for readability. All assertions use exact rational bounds.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from functools import lru_cache
import json

assert __debug__
root=Path(__file__).resolve().parents[1]
trial=json.loads((root/'proof/Ordinary-lower/match/trial.json').read_text())
new=root/'checks/proof/I67/data'
cuts=json.loads((new/'base.json').read_text())
motion=json.loads((new/'motion.json').read_text())
for i,t in enumerate(trial):
    assert t['c']==cuts['pieces'][i+9]['coefficients'] and t['v']==motion['cs'][i]
    assert t['r']==cuts['cuts'][10+i] and t['speed']==motion['cuts'][i]
    assert list(map(F,cuts['pieces'][9-i]['coefficients']))==[(-1)**(k+1)*F(c) for k,c in enumerate(t['c'])]
    assert -F(cuts['cuts'][9-i])==F(t['r'])
R=[F(t['r']) for t in trial]
V=[F(t['speed']) for t in trial]
C=[list(map(F,t['c'])) for t in trial]
U=[list(map(F,t['v'])) for t in trial]
assert len(trial)==6 and min(V)>0
def jumps(data):
    return [sum((-1)**k*x for k,x in enumerate(right))-sum(left) for left,right in zip(data,data[1:])]
D=jumps(C)
DD=jumps(U)
w=[right[0]-left[0] for left,right in zip(C,C[1:])]
assert min(w)>0

# Machin and alternating arctangent. Bound one standard Gaussian normalization.
def atan(d,k):
    return sum(F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(k+1))
piL=16*atan(5,31)-4*atan(239,10)
piH=16*atan(5,32)-4*atan(239,11)
g0=F('.39894228040143267793994605993438186847')
g1=g0+F('1e-38')
assert 2*piH*g0*g0<1<2*piL*g1*g1

# Positive survival as density times Mills ratio. If M_j = int_0^inf
# u^j exp(-zu-u^2/2) du, M_k/M_{k-1}=k/(z+M_{k+1}/M_k).
# Thus M_257/M_256 is in (0,257/z) and M_0=1/(z+M_1/M_0).
scale=10**42
def up(f):
    return F(-((-f*scale)//1),scale)
def down(f):
    return F((f*scale)//1,scale)
def sqrtup(f):
    return F(isqrt((f*scale**2)//1)+1,scale)
@lru_cache(None)
def gaussian(x):
    z=x/5
    assert F(3)<x<F(49)
    a=-z*z/128
    term=poly=F(1)
    for k in range(1,31):
        term*=a/k
        poly+=term
    # Truncations 29, 30 bracket e^a. Exponentiate by repeated squaring.
    lo,hi=down(poly-term),up(poly)
    for k in range(6):
        lo,hi=down(lo**2),up(hi**2)
    assert lo>0
    low,high=0,257/z
    for k in range(256,0,-1):
        low,high=down(k/(z+high)),up(k/(z+low))
    return down(g0*lo/(z+high)),up(g1*hi/(z+low)),down(g0*lo/5),up(g1*hi/5)
def ql(x):return gaussian(x)[0]
def qh(x):return gaussian(x)[1]
def gl(x):return gaussian(x)[2]
def gh(x):return gaussian(x)[3]

energy=F('1e-15')
budget=F('.166922310095540647682618268095951')-F('.16692231009554017380')+F('3.303e-16')
assert budget==F('8.04182618268095951e-16')<F('.9')**2*energy
assert energy<F('7.078e-8')*F('.000119')**2
b=F('.00012')
L=[r-b*v for r,v in zip(R,V)]
H=[r+b*v for r,v in zip(R,V)]
a=F('.04')
dlo=[d-b*abs(dd) for d,dd in zip(D,DD)]
dhi=[d+b*abs(dd) for d,dd in zip(D,DD)]
assert min(dlo)>6 and all(H[i]<L[i+1] for i in range(5))
slope=2*w[0]*V[0]*gl(H[0])
assert slope>F('.85191')
def omit(x):
    return 2*w[4]*x*gh(L[4]-x)
om=omit(F('.0227'))
assert om<F('4.01e-11') and om/slope<F('5e-11')
assert omit(F('.00702'))/slope<F('2e-11')
dlog=max(abs(DD[i])/dlo[i]+H[i]*V[i]/25 for i in range(4))
assert 1/(1-dlog*F('5e-11'))<1+F('3e-10')
speed=sqrtup(2*sum(a*dhi[i]*(gh(L[i])*V[i])**2/gl(H[i]) for i in range(4)))
assert speed<F('.199')
assert sqrtup(1+F('3e-10'))*F('1e-6')+speed*F('5e-11')<F('1.00011e-6')
print('Phase slope lower, omitted term upper, retained rank speed upper',float(slope),float(om),float(speed))
assert sum(map(abs,C[0]))<F('.118') and U[0][0]==1 and sum(map(abs,U[0][1:]))<F('.000085')
tilt=F('.000085')+F('.118')*R[0]*V[0]/25
assert F('.000119')*(1+tilt)+F('2e-6')*sqrtup(1/F('.48'))<F('.000124')
ell=F('.9')*sqrtup(F('.00228')**2+(F('1.31')*F('.00246'))**2)+F('4e-9')+F('1.31')*F('.004650')+F('.000015')
assert ell<F('.009661')
assert F('.002215')+F('.004650')+b*V[4]+abs(F('31.97209689073855')-R[4])<F('.00702')
assert max(H[5]-F('40.359'),F('40.386')-L[5])<F('.016')

errors=[F('1.00011e-6')*sqrtup(gh(L[j])/(a*dlo[j])) for j in range(4)]
errors.extend([qh(L[4]-F('.0227'))-ql(L[4]),qh(L[5]-F('.016'))-ql(L[5]),0])
L.append(F('48.78'))
assert 1-2*qh(L[0])-2*F('1e-6')*sqrtup(gh(L[0])/(a*dlo[0]))>F('.48')
relative=[2*errors[0]/(1-2*qh(L[0]))]
for i in range(1,7):
    floor=ql(H[i-1])-qh(L[i])
    assert floor>0
    relative.append((errors[i-1]+errors[i])/floor)
print('Relative mass upper bounds',list(map(float,relative)))
assert max(relative[:5])<F('.004') and relative[5]<F('.030169') and relative[6]<F('.026594')

assert F('44.5947')-F('.03854')*25/F('40.359')>F('44.5706')
assert F('44.625023')+F('.03854')*(F('48.78')-F('40.359'))<F('44.94957')
assert F('44.5947')+F('.0176')*(F('44.5947')-F('40.386')-F('.0241'))-F('.0241')+F('4.15')>F('48.79424')
assert qh(F('48.79424'))/(ql(F('40.386'))-qh(F('48.79424')))<F('2.56e-7')
print('Joint log allowance',float(ell),'PASS')
