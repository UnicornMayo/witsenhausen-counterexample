"""Use the published enclosure routines, replacing both elimination routines with row tests."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os, sys
import flint
from flint import arb as R,ctx

if not __debug__: raise RuntimeError("Keep assertions enabled")
os.fstat(int(os.environ['WITS_SHARED_SLOT_FD']))
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[2]
manifest={p:h for h,p in (line.split("  ",1) for line in (root/'verification/manifest.sha256').read_text().splitlines())}
def checked(p):
    data=(root/p).read_bytes()
    assert sha256(data).hexdigest()==manifest[p]
    return data

scales={9:[2,5,7,5,7,7,4,2],11:[1,2,4,9,6,6,9,4,2,1],13:[1,1,2,4,9,6,6,9,4,2,1,1]}
def margins(M,p):
    t=R(1)/6
    lam=R('.012')
    # Upper triangle of beta I - Q. The phase square is added *before* absolute values.
    n=len(p)
    assert n in (8,10,12)
    assert all(x>=0 for x in p)
    s=scales[n+1]
    def stencil(i):
        return [(j,R(1) if i==j else t) for j in range(max(0,i-1),min(n,i+2))]
    def entry(i,j):
        return M[min(i,j)][max(i,j)]
    P=[sum(x*p[h] for h,x in stencil(i)) for i in range(n)]
    def loc(i,j):
        return sum(x*y*entry(h,k) for h,x in stencil(i) for k,y in stencil(j))
    D=[]
    for i in range(n):
        row=loc(i,i)+lam*P[i]**2
        for j in range(n):
            if i==j:continue
            if abs(i-j)>5:
                assert loc(i,j).is_zero()
                row-=lam*P[i]*P[j]*s[j]/s[i]
            else:row-=abs(loc(i,j)+lam*P[i]*P[j])*s[j]/s[i]
        D.append(row.lower())
    return D
def assemble(pieces,p,goal):
    n=len(p)
    M=[[goal if i==j else R(0) for j in range(n)] for i in range(n)]
    for w,v in pieces:
        nz=[(j,t) for j,t in enumerate(v) if not t.is_zero()]
        assert not nz or nz[-1][0]-nz[0][0]<=3
        for i,x in nz:
            for j,y in nz:
                if i<=j:M[i][j]-=w*x*y
    return M
def record(M,p):
    d=margins(M,p)
    records.append(d)
    return min(d)
def checkJ(pieces,p,goal):
    lower=record(assemble(pieces,p,goal),p)
    return lower>0,lower
def report(n,N):
    assert len(records)==N
    m=list(map(min,zip(*records,strict=True)))
    print(n,N,'min row lower bounds in millionths',*[int((v*10**6).lower().floor().unique_fmpz()) for v in m],flush=True)
    assert min(m)>R({9:".013",11:".015",13:".005"}[n])
    records.clear()
def main():
    print('Python',sys.version.split()[0],'python-flint',flint.__version__,flush=True)
    v=root/'verification'
    for file in ('price/strict/matrix67.py','price/I67/model67.py'):
        checked('verification/'+file)
    sys.path[:0]=[str(v/t) for t in ('price/strict','price/I67')]
    import matrix67 as I
    I.certify=record
    I.analytic()
    I.cell(13,1,0)
    report(13,1)
    with TemporaryDirectory() as d:
        for name in ('verification/entry/price70/ranks.py','verification/entry/price70/basis.json','proof/Ordinary-lower/match/trial.json'):
            (Path(d)/Path(name).name).write_bytes(checked(name))
        sys.path.insert(0,d)
        import ranks as J
        J.analytic()
        J.verify_matrix=checkJ
        for n,N in [(11,12),(9,120)]:
            g=J.constants(n)
            bounds=[J.compare(n,N,j,g) for j in range(N)]
            print(n,'max centered',max(r[1] for r in bounds).str(10),flush=True)
            report(n,N)
records=[]
if __name__=='__main__':
    main()
    print('PASS fixed three-cut rows on all three phase ranges')
