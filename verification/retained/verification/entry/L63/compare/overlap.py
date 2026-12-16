"""Audit disjunction, exclusions, and all exported coordinates against an earlier run.
The old receipt is an independent consistency test. It does not constrain the new run.
"""
import ast, json, hashlib, os
from pathlib import Path
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
x=(here.parent/'physical'/'cover62.log').read_text()
p=here/'old.log'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='aedd5208629fc356e86761f799735272eb1c31cc2580315805f596ef3e748f39'
y=p.read_text()
tags=Counter()
def index(txt):
    assert 'CLOSED physical rows before 7.25' in txt and "'raised': 0" in txt
    return [json.loads(i[4:]) for i in txt.splitlines() if i.startswith("ROW ")]
A,B=map(index,(x,y))
assert len(A)==len(B)==56
drop={}
for s in x.splitlines():
    if not s.startswith('disjoint '):continue
    _,n,a,b,t=s.split(' ',4)
    key=tuple(map(int,(n,a,b)))
    tr,data=t.split('] [',1)
    tr=ast.literal_eval(tr+']')
    stage=tr[-2][0]
    assert tr[-1][0]=='cap' and stage in ('geom','center_test','locate')
    (l,r),(p,t)=json.loads('['+data)
    margin=max(l-t,p-r)
    assert margin>0 and key not in drop
    drop[key]=margin
    tags[stage]+=1
assert len(drop)==21
print('disjoint exclusions',tags,'smallest margin /1e9',min(drop.values()))
Q=10**9
tot=Counter()
def add(x,y):return [a+b for a,b in zip(x,y)]
def mul(x,z):return sorted(t*z for t in x)
def hit(tag,x,y):
    assert max(x[0],y[0])<=min(x[1],y[1]),(tag,x,y)
    tot[tag]+=1
def real(tag,x,y,upper=False):
    if isinstance(x[0],list):
        assert len(x)==len(y)
        for a,b in zip(x,y):real(tag,a,b,upper)
    elif upper:
        assert x[1]>0 and y[1]>0
        hit('upper',[0,x[1]],[0,y[1]])
    else:hit(tag,x,y)
def arms(first,second,n,lo,hi):
    # Compare actual cuts and means by translating their affine gauges.
    assert len(first)==len(second)==17
    def proj(row,j,b):
        where,i=(0,j) if j<n else (2,1+j-n)
        return add(mul(add(row[where][i],row[4][j]),Q),mul(row[where+1][i],b))
    for j in range(2*n):
        for b in [lo,hi]:hit('projection',proj(first,j,b),proj(second,j,b))
    for j in range(5,17):
        if j==10:
            assert len(first[j])==len(second[j])==n+1
            for a,b in zip(first[j],second[j]):
                assert len(a)==len(b)==6
                for k in range(6):real('shape',a[k],b[k],k==5)
        else:real('physical',first[j],second[j],j in [12,13,14])
for n,l,r,num,surv,m0,m1 in [(4,-162000,1650000,20,11,-374000,915907000),(3,-12000,3670000,36,24,915484000,3257285000)]:
    a0=l
    lo=[];hi=[];count=0
    for (k,a,b,v,d),(j,c,e,u,f) in zip(A,B):
        assert (k,a,b)==(j,c,e) and (v is None)==(u is None)
        if k!=n:continue
        count+=1
        assert a0==a<b
        a0=b
        assert ((k,a,b) in drop)==(v is None)==(d is None)
        if v is None:continue
        hit('beta',v,u)
        lo.append(max(a*1000,v[0]));hi.append(min(b*1000,v[1]))
        assert lo[-1]<=hi[-1]
        assert len(d)==len(f)==2
        for p,t,lng in zip(d,f,(n,4)):arms(p,t,lng,lo[-1],hi[-1])
    print('row',n,count,len(lo),min(lo),max(hi))
    assert (a0,count,len(lo))==(r,num,surv) and m0<=min(lo) and max(hi)<=m1
def probe(x):
    return [json.loads(a.split(' ',3)[3]) for a in x.splitlines() if a.startswith('before separation ')]
for v,u in zip(probe(x),probe(y)):
    for j in range(5):real('probe',v[j],u[j],j==4)
print(tot)
print("PASS disjunction and export consistency")
