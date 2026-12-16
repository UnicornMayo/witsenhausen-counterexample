"""Proof checks for the shorter physical cover. Run under the project supervisor.
Only the physical modules and the signed trial coefficients come from 4ac6ca0.
No old noncentral physical enclosures, discarded cells or fitted policies are used.
"""
from joincheck import *
from signed import signed

import hashlib
from flint import __version__ as flint_version

def coarse(n,B):
    # All noncentral cells use the same geometry except the number and types of rows.
    x,y=geo.chain(n,B),geo.chain(4,-B)
    if n==4:x.u[1]=iv('2.68','11.02')
    for j in range(22):
        x.geom(); y.geom()
        x.population(y); y.population(x)
        x.iterate(y); y.iterate(x)
        x.u[0]=cap(x.u[0],-y.u[0]); y.u[0]=-x.u[0]
    return [x,y]

def run(B,S,central):
    n=S[0].n
    z=V=None
    for i in range(6 if central else 4):
        V=refresh(S,V)
        assert not der.post_launch and len(V)==n+5
        assert all(m[1]<r('.01') and m[5]>0 for m in V)
        update(S); force(S); update(S)
        z,p,ramp=secant(B,S,5,z)
        force(S); update(S)
        if central:locate(S,V)
    return V,p,ramp

def check(n,a,b,width):
    print('positive edges and original closed interval',n,a,b,flush=True)
    B=iv(a,b)
    S=initial(B,n,coarse(n,B))
    force(S); update(S)
    V,p,ramp=run(B,S,False)
    if n==3:
        j=r('4.04'); h=r('.30')
        loss=r('.039675')*(j/2+j/(1-(-h*j).exp())-1/h)
        assert loss<r('.18') and S[1].d[0]<r('6.53')
        assert (r('6.53')+loss)/2<r('3.36')
        B=cap(B,iv(0,'3.36'))
        print('left spacing upper, two center shifts',hi(S[1].d[0]).str(9),hi(loss).str(9))
    return signed(B,S,V,p,ramp,width)

def central():
    # Keep the original central line and the same two pre-departure observations.
    import contextlib,io
    stream=io.StringIO()
    B=iv(R(-57000)/10**6,R(57000)/10**6)
    S=initial(B,4,geo.run(B,4))
    force(S); update(S)
    V,p,ramp=run(B,S,True)
    with contextlib.redirect_stdout(stream):
        v=rounded(center_test(S,V,p,ramp))
        probes(S,V,False)
    records=export(S,p,ramp,V)
    row=[4,-57000,57000,v,records]
    frozen=(E/'proof/Ordinary-lower/match/L63.txt').read_text().splitlines()
    stored=[json.loads(x[4:]) for x in frozen if x.startswith('ROW [4,-57000,57000,')]
    assert stored==[row]
    selected=lambda lines:[s for s in lines if s.startswith('before separation ')]
    assert len(selected(frozen))==2 and selected(stream.getvalue().splitlines())==selected(frozen)
    print('PASS central row and two before-separation records unchanged')

def main():
    assert ctx.prec==192 and flint_version=='0.9.0'
    manifest={name:digest for digest,name in (line.split('  ',1) for line in (E/'verification/manifest.sha256').read_text().splitlines())}
    for p in (E/'verification/entry/L63/physical').glob('*.py'):
        assert hashlib.sha256(p.read_bytes()).hexdigest()==manifest[str(p.relative_to(E))]
    extension()
    completion()
    outputs=[]
    for n,pts,w in [(4,['.057','.588','1.119','1.65'],'.00195'),
                    (3,['1.65','2.15','2.65','3.16','3.67'],'.0023')]:
        for a,b in zip(pts,pts[1:]):
            outputs.append(check(n,a,b,w))
    print('worst bounds for sign, mass, radius, long endpoint',*[f(x).str(12) for f,x in zip([min,max,max,min],zip(*outputs))])
    central()
    assert not der.post_launch and not der.counts['raised']
    assert report["denominator"]>r(".989") and report["secant"]>r(".777") and report["evaluations"]==290
    print('profile checks',report)
    print('PASS all physical cells with no exclusions')
if __name__=='__main__':main()
