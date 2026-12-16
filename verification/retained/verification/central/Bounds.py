"""Exact long-family data loader, including both endpoint restrictions."""
from pathlib import Path
from hashlib import sha256
import json
from fractions import Fraction
from flint import fmpq as Q, fmpq_poly as Poly, ctx
if not __debug__:
    raise RuntimeError("The proof needs assertions enabled")
ctx.prec=224

def exact(s):
    x=Fraction(s)
    return Q(x.numerator,x.denominator)
def load(root):
    def get(path,digest):
        raw=(Path(root)/path).read_bytes()
        assert sha256(raw).hexdigest()==digest
        return json.loads(raw)
    motion=get("verification/price/I67/data/motion.json",
        "b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc")
    base=get("verification/price/I67/data/base.json",
        "0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41")
    trial=get("proof/Ordinary-lower/match/trial.json",
        "5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67")
    q=list(map(exact,base["cuts"][3:17]))
    v=[exact(motion["cuts"][min(abs(i-6),abs(i-7))]) for i in range(14)]
    c=[list(map(exact,z["coefficients"])) for z in base["pieces"][3:16]]
    w=[]
    for j in range(13):
        z=list(map(exact,motion["cs"][abs(j-6)]))
        z.extend([Q(0)]*(19-len(z)))
        w.append([(-1 if j<6 and k%2 else 1)*x for k,x in enumerate(z)])
        assert len(c[j])==len(w[j])==19
    for j in range(14):
        assert q[j]==-q[-1-j] and v[j]==v[-1-j]
    for j in range(13):
        for k in range(19):
            assert c[j][k]==(-1)**(k+1)*c[12-j][k]
            assert w[j][k]==(-1)**k*w[12-j][k]
    for i,row in enumerate(trial):
        assert (q[7+i],v[7+i])==(exact(row['r']),exact(row['speed']))
        assert c[6+i]==list(map(exact,row['c']))
        assert w[6+i]==list(map(exact,row['v']))+[Q(0)]*(19-len(row['v']))
    # The last base action is restricted before adding the velocity.
    s=Poly([0,1])
    leg=[Poly([1]),s]
    for i in range(2,19):
        leg.append(((2*i-1)*s*leg[-1]-(i-1)*leg[-2])/i)
    end=exact("48.78")
    t=Poly([end-q[13],end-q[12]])/(q[13]-q[12])
    rem=sum((x*P(t) for x,P in zip(c[12],leg)),Poly([]))
    shift=c[12][0]
    for k in range(18,-1,-1):
        c[12][k]=rem[k]/leg[k][k]
        rem-=c[12][k]*leg[k]
    assert not rem
    shift-=c[12][0]
    assert abs(shift)<exact(".011")
    q[13]=end
    v[13]=Q(0)
    # A whole-path comparison uses both ends at once. Reflect the
    # restricted base panel. The velocities were already reflected.
    q[0], v[0] = -end, Q(0)
    c[0] = [(-1)**(k+1)*u for k,u in enumerate(c[12])]
    assert all(q[i]==-q[-1-i] and v[i]==v[-1-i] for i in range(14))
    assert all(c[i][k]==(-1)**(k+1)*c[12-i][k] and w[i][k]==(-1)**k*w[12-i][k]
               for i in range(13) for k in range(19))
    return q,v,c,w,shift
