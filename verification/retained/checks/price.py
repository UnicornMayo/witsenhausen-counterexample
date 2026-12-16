"""Independent phase test at nine roots and zero, using original collocation routine."""
from pathlib import Path
from hashlib import sha256
import sys,os
from flint import arb as A,ctx
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
folder=Path(os.environ['SIGNALING_ROOT'])/'proof/I67'
sys.path.insert(0,str(folder))
import price67 as P, cert67 as C
print('price.py',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
for f,h in [('cert67','e4f0f274fa41271a9ae9e94927abf248f6a81cb234d81b01447a665aece49947'),('price67','4f2d3f3ffaad4903a14a816d537b0b9d30876611876dfb15bec5b7b0db322e9c')]:
    assert sha256((folder/(f+'.py')).read_bytes()).hexdigest()==h
ctx.prec=240
r=A(C.envelope(13))**2
C.constants()
J,F,R=C.real()
assert J+345*F+A('31.25')*R<A('1e-31')
# Higher orders decrease all these error bounds. The same strip and arc apply.
P.G=54;P.L=108;P.H=P.J=64
assert P.H-45-1/A(P.G)>A('17.9')
params=P.integration(13,40)
B=A('.000247');delta=A('1e-31')
def evalnet(b):
    j,f,z=P.sample(params,b)
    assert f<A('1e-18') and z<A('1e-18')
    net=j-345*f-A('31.25')*z
    print('b/net',b.str(10),net.str(42),flush=True)
    return net
c=evalnet(A(0))
assert c-delta>A('.16692231009554064768247581')
m=9
samples=[evalnet(B*((2*i+1)*A.pi()/(4*m)).cos())-c for i in range(m)]
# Subtract the very same computed constant at every root. All nonconstant modes cancel it.
co=[sum(samples[i]*(k*(2*i+1)*A.pi()/(2*m)).cos() for i in range(m))*2/m for k in range(1,m)]
cost=2*delta*sum(i*i for i in range(1,m))+4*A('1e13')*m*m/r**m/(1-(1+1/A(m))**2/r)
slope=(co[0]-sum(k*k*abs(v) for k,v in enumerate(co[1:],2))-cost)*2/B**2
print('lower at zero',(c-delta).str(40),'derivative errors in u',cost.str(12),'minimum slope',slope.str(24))
assert slope>A('1.08458e-7')
print('PASS continuous phase price at changed orders')
