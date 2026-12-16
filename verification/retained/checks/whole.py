"""Separate full-source verifier. The only shared numerical input is base.json."""
import os,sys,json
from pathlib import Path
from hashlib import sha256
from flint import arb as R, arb_mat as Mat, fmpq,ctx
from fractions import Fraction
assert __debug__ and 'WITS_SHARED_SLOT_FD' in os.environ
root=Path(os.environ["SIGNALING_ROOT"])
f=root/'proof/I67/data/base.json'
assert sha256(f.read_bytes()).hexdigest()=='0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41'
data=json.loads(f.read_bytes())
print('whole.py',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
ctx.prec=234
one=R(1)
def density(x):return (-x*x/2).exp()/(2*R.pi()).sqrt()
def value(t,c):
    last=R(1);now=t
    out=c[0]+c[1]*t
    for j in range(2,len(c)):
        last,now=now,((2*j-1)*t*now-(j-1)*last)/j
        out+=c[j]*now
    return out
cuts=list(map(R,data['cuts']))
rows=[list(map(R,r['coefficients'])) for r in data['pieces']]
assert len(cuts)==20 and len(rows)==19 and all(len(c)==19 for c in rows)
for i,j in enumerate([0,-1]):
    # Extension is the edge shift plus 2e-11 times the displacement from the edge.
    x=abs(cuts[j])
    assert x>80 and abs(R(data["exterior"][i]["shift"]))<x+10
    assert all(abs(u)>69 and sum(map(abs,rows[j]))<abs(u)+10 for u in cuts[:2] if j==0)
    assert all(abs(u)>69 and sum(map(abs,rows[j]))<abs(u)+10 for u in cuts[-2:] if j==-1)
assert R('.04')*(2+10/ R(69))**2+(1+75/R(69))**2<6
deg=44
rule=[R.legendre_p_root(deg,k,weight=True) for k in range(deg)]
assert all(-1<u<1 and w>0 for u,w in rule)
assert all(rule[i][0]>rule[i+1][0] for i in range(deg-1))
for k in range(2*deg):
    assert sum(u**k*w for u,w in rule).contains(fmpq(1+(-1)**k,k+1))
atoms=[];mass=[];move=R(0)
for j in range(1,18):
    row=rows[j]
    left,right=cuts[j:j+2];length=right-left
    assert 0<length<11 and abs(left)<70 and abs(right)<70
    assert sum(map(abs,row))<65 and sum(map(abs,row[1:]))<R('.20')
    assert sum(4**k*abs(row[k]) for k in range(1,19))<1
    m=R(0)
    for z,w in rule:
        x=left+(1+z)*length/2
        u=value(z,row)
        weight=density(x/5)*w*length/10
        assert weight>0 and abs(u)<65
        move+=weight*(x-u)**2/25
        atoms.append((u,weight));m+=weight
    mass.append(m)
assert sum(mass)<2
for j in range(16):
    d=rows[j+2][0]-rows[j+1][0]
    assert 6<d<R("10.3") and d*(d-R(".4"))/2-abs((mass[j+1]/mass[j]).log())>14
strip=R('.22')
eps=1/(R(14).exp()-1)
assert ((strip*R('5.35')).cos()-eps)/(1+eps)>R('.30')
assert 2*(strip**2/2).exp()*65**2*(1+1/R('.30'))<50000
assert R('5.5')*(R('.04')*150**2+R('.5').exp()*131**2)<200000
assert (R(121)/50).exp()*density(R(0))/5<1
# Phase 1/3 of a mesh. Integrate all three posterior moments explicitly.
G=76; H=90; columns=171; blocks=80
assert blocks*columns==2*H*G
start=one/(3*G)-H
def powers(t,n,c):
    out=[c]
    for k in range(n-1):out.append(t*out[-1])
    return out
V=Mat([powers((u/G).exp(),columns,w*(u*start-u*u/2).exp()) for u,w in atoms])
def moment(j):return Mat([powers((columns*u/G).exp(),blocks,u**j) for u,w in atoms]).transpose()*V
D,N,T=map(moment,range(3))
sumv=R(0)
for i in range(blocks):
    for j in range(columns):
        p=D[i,j];assert p>0
        v=T[i,j]-N[i,j]**2/p
        assert v>0
        y=start+one*(i*columns+j)/G
        sumv+=density(y)*v/G
price=move+sumv
obs=50000*(2/((2*R.pi()*G*strip).exp()-1)+2*density(R(24))/24)
assert H-1/one/G-65>24
src=17*200000*11*one/4**(2*deg)
t=R(69)/5
tail=300*((t/R(2).sqrt()).erfc()/2+t*density(t))
assert tail<R('7.36e-39')
print('atoms, mesh count',len(atoms),columns*blocks)
print('movement and fitted variance',move.str(50),sumv.str(50))
print('observation, source, remaining source errors',*[q.str(12) for q in (obs,src,tail)])
lo=price-obs-src
hi=price+obs+src+tail
print('full cost',lo.str(48),hi.str(48))
assert lo>R('.166922310095540647682618268095948')
assert hi<R('.166922310095540647682618268095951')
print('PASS independent whole-source upper')
