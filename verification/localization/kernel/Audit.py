"""Argument: root of the unmodified 3479729 manuscript. No writes."""
import sys, ast, runpy, contextlib, io, hashlib, operator
from pathlib import Path
from flint import fmpq_mpoly_ctx, arb, ctx
import flint

assert __debug__ and flint.__version__ == "0.9.0"
root = Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).parent/"../base").resolve()
manifest = (root/"verification/manifest.sha256").read_bytes()
assert hashlib.sha256(manifest).hexdigest()=="23bd699c16e4e30f9c81975b71ce4d4cc432784002ff14ce72cd5988fe15f5bc"
for line in manifest.decode().splitlines():
    dig,path=line.split("  ",1)
    assert hashlib.sha256((root/path).read_bytes()).hexdigest()==dig, path

# Compare active LowDegree polynomials with independent posterior integration.
src = (root/"verification/methods/LowDegree.py").read_text()
fn = next(n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name=="compact")
def rhs(tree,name):
    exprs=[s.value for s in tree if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Name) and s.targets[0].id==name]
    assert len(exprs)==1,name
    return exprs[0]
def poly(n,env):
    if isinstance(n,ast.Constant):
        assert isinstance(n.value,int)
        return n.value
    if isinstance(n,ast.Name):return env[n.id]
    if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return -poly(n.operand,env)
    if isinstance(n,ast.BinOp):
        op={ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul,ast.Pow:operator.pow}[type(n.op)]
        return op(poly(n.left,env),poly(n.right,env))
    if isinstance(n,ast.Subscript) and isinstance(n.value,ast.Name):
        return env[n.value.id][poly(n.slice,env)]
    raise TypeError(ast.dump(n))
def assign(tree,names,env):
    for name in names.split():
        env[name]=poly(rhs(tree,name),env)

names="X a b c f k q u2 alpha p t P R".split()
ring=fmpq_mpoly_ctx.get(names)
X,a,b,c,f,k,q,u2,al,p,t,P,R=ring.gens()
Y,A,B,be=1-X,1+a,1+f,1-al
env=dict(zip(names,ring.gens()),Y=Y)
def draws(w):
    # P=U/d and R=V/d have independent unnormalized tilted moments.
    terms=w.to_dict()
    return sum(ring.from_dict({m[:-2]+(0,0):z})*[A,b,c][m[-2]]*[B,k,q][m[-1]] for m,z in terms.items())
T=draws((1-P-R)*((X-P)*(Y-R)-u2))
L=draws((1-R)*(Y-R)-P*(P-X))
Rsite=draws((1-P)*(X-P)-R*(R-Y))
Diff=draws(1-P-R)
assign(fn.body,'D da I O U V J L B',env)
D,da,I,O,U,V,J=(env[n] for n in 'D da I O U V J'.split())
rho=be*a+al*f
M=1+rho
def estimate(v,w,x,z):return v+be*w+al*x-al*be*z
def args(tree,name,expected):
    r=rhs(tree,name)
    assert r.func.id==expected
    return r.args
ft=estimate(*(poly(n,env) for n in args(fn.body,'ft','estimate')[:4]))
lin=D*(al*a+be*f)+U+V
assert T==M*(D+lin)+ft
energy=next(n for n in fn.body if isinstance(n,ast.FunctionDef) and n.name=='energy')
assert ast.unparse(energy.body[-1].value)=="estimate(Z * (1 / (1 + ac)), -a * F0, -f * F1, t * da ** 2, res)"
for name,action,point,target in [('fl',A,Y,L),('fr',B,X,Rsite)]:
    g=args(fn.body,name,'energy')
    v,i,F0,F1,z,sgn=[poly(g[j],env) for j in (0,1,2,3,4,7)]
    Z=poly(rhs(energy.body,'Z'),dict(env,I=i,sign=sgn))
    lin0=be*F0+al*F1
    quad=estimate(Z,-action*a*F0,-action*f*F1,action*z*da**2)
    assert target==action*M*(point+lin0)+quad
jloop=next(n for n in ast.walk(fn) if isinstance(n,ast.For) and any(isinstance(l,ast.Assign) and isinstance(l.targets[0],ast.Name) and l.targets[0].id=='Z' for l in n.body))
e=dict(env)
assign(jloop.body,'U L Z',e)
assert p*L-t*Diff==A*(M*e['U']+e['L']+be*e['Z'])+(p*I+t*b)*da

# Integration by parts, followed by Hermite recursion for the linear means.
def dscaled(w):
    return sum(z*w.derivative(names.index(nn)) for nn,z in [('X',u2),('a',b),('b',c),('f',-k),('k',-q)])
def ca(w):return Y*w+dscaled(w)
def cb(w):return X*w-dscaled(w)
assert ca(D*a)+cb(D*f)+U+V==X*(Y**2-u2)*a-Y*b+Y*c+Y*(X**2-u2)*f-X*k+X*q
assert cb(Y*da)+I-O==(X*Y+u2)*da+b-c-k+q
fields=next(n for n in fn.body if isinstance(n,ast.FunctionDef) and n.name=='fields')
add={n.target.id:n.value.right.args[0] for n in ast.walk(fields) if isinstance(n,ast.AugAssign) and n.target.id in ('T','L') and isinstance(n.value,ast.BinOp)}
H=[1,X]
for j in range(1,8):H.append(X*H[-1]-j*u2*H[-2])
for j in range(2,8):
    w,z,jj=H[j],j*u2*H[j-1],j*(j-1)*u2**2*H[j-2]
    v=dict(env,H=H,x=X,y=Y,j=j)
    assert poly(add['T'],v)==X*(Y**2-u2)*w-Y*z+Y*jj
    assert poly(add['L'],v)==-(X*Y+u2)*w+z-jj
print("PASS active compact pressure, both sites, derivative kernel, IBP and Hermite polynomials")

# Enumerate the remote terms for both chain lengths. Each log mass is linear
# in independent edge log ratios. Optimize it exactly on the input box.
bands=[(-554,2202),(765,4384),(1747,5765),(2700,8518)]
for nw in (3,4):
    labels=range(-4,nw+1)
    edges=list(labels)[:-1]
    def path(i):
        return [int(min(0,i)<=j<max(0,i)) for j in edges]
    def check(terms,short,allterms):
        assert sum(c-a==2 for a,b,c,i in terms)<=short and len(terms)<=allterms
        for a,b,c,i in terms:
            assert a<b<c and a<=i<=c
            logs=0
            for j,pa,pb,pc,pi in zip(edges,*map(path,(a,b,c,i))):
                edge=-j-1 if j<0 else (3 if j==2 and nw==3 else j)
                logs+=max((pb+pi-pa-pc)*d for d in bands[edge])
            assert logs<=(5765 if c-a==2 else 8518*(c-a))
    for j in edges:
        i=j+int(j>=0)
        terms=[(a,a+1,c,i) for a in labels for c in labels if a<=j<c and c-a>1]
        terms+=[(*sorted((j,j+1,k)),i) for k in labels if k not in (j,j+1)]
        check(terms,4,26)
    for i in labels:
        terms=[(min(i,k),min(i,k)+1,max(i,k),i) for k in labels if abs(i-k)>1]
        terms+=[(*sorted((i,j,k)),i) for j in labels if abs(i-j)==1 for k in labels if k not in (i,j)]
        check(terms,6,22)
print("PASS span counts and log mass factors for every cut and site on both chains")

# Independent directed scalar guards. Includes both alternatives for the end.
ctx.prec=192
def r(x):
    return x if isinstance(x,arb) else arb(str(x))
def q(x):
    return (x/r(50).sqrt()).erfc()/2
a,c,h,eps=map(r,(".04",".08",".364","1e-11"))
V=r(".005")
assert V*(V/2).exp()*(((r("6.5")*h).exp()-1)/h).max(r("6.5")+h/2)<r(".135")
for T,w,L in [("20.90","5.12",".020"),("27.66","6.68",".00117")]:
    x=r(T)-r("1e-9")
    rr=q(x)/(q(x-r(w)+r("2e-9"))-q(x))
    assert rr<r(L)
assert r("4.40")+25/(r("20.90")-eps)+2*eps<r("5.60")
assert (r("2.85")**2+r("4.25")).sqrt()-r("2.85")<r(".75")
assert r("4.40")*(1-r(".04240"))-eps>r("4.209")
assert r("4.96")-r(".196")>r("4.60")
assert r(".08")*r("6.35")*r(".00017")+r("2e-7")<r(".000087")
assert r("1.006")**2*r("1.028")**2<r("1.08")
assert r(".17")+r(".04")*r(".04330")*r("4.61")**2+r("2e-10")<r(".21")
kap=20*c*r(".04330")*eps
rtie=c*r("8.98")*eps+2*kap
assert kap<r("7e-13") and rtie<r("9e-12")
assert kap/(a/4)+r(".04330")*4*eps*(2+4*eps)<r("1e-10")
for gg,es,ef in [("4.92",".00008",".00018"),("5.706","1e-7","2e-7")]:
    g=r(gg)
    assert (2*g+1)**2>10*(2*g+h)
    assert g*g>r("8.518")+r(11)/3
    B2=r("1.08")*(2*g+1)**3*(r("5.765")-g**2).exp()
    B3=r("1.08")*(3*g+1)**3*(r("25.554")-2*g**2).exp()
    force=4*B2+26*B3
    site=(6*B2+22*B3)/5
    assert site+r("1e-10")+4*rtie<r(es)
    assert 2*force+c*eps<r(ef)
    print("PASS remote at",gg,"cumulative and site",force.str(10),site.str(10))
K0=r(".01")-2*r("8e-9").log()
assert K0<38 and c+2*(3+K0)<100
assert 2*K0*r("1.27")+3<100
assert 100*r(7)/720/(1-8*h**2/49)<r(".998")**2
assert r(".01")/2/(1-h)<r(".01")
assert r(".364")**2/4<r(".25")
for d,l in [("4.92","5.765"),("5.27","8.518"),("6.07","8")]:
    d,l=r(d),r(l)
    assert d*d>l+2*d+3 and d*d>l+(23 if d>6 else 15)
print("PASS endpoint, mass, shift, entropy and Taylor guards")

# Historical kernel.py checks another implementation. Run the two relevant
# scalar certificates and every coarse rectangle on patched source inputs.
phy=root/'verification/entry/L63/physical'
shift=runpy.run_path(str(root/'checks/shifted.py'))
sys.path.insert(0,str(phy))
with contextlib.redirect_stdout(io.StringIO()) as report:
    runpy.run_path(str(phy.parent/'ray_rational.py'))
    runpy.run_path(str(phy/'entrance61.py'))
    shift['elementary']()
    filename='verification/entry/L63/physical/entry.py'
    src=(root/filename).read_text()
    for old,new in shift['patch'][filename]:
        assert src.count(old)==1
        src=src.replace(old,new)
    exec(compile(src,filename,'exec'),dict(__name__='__main__',__file__=str(root/filename)))
for msg in ["PASS rational continuation checks","PASS launch constants","PASS elementary tilted-source debits","PASS compact"]:
    assert msg in report.getvalue()
    print(msg)
print("PASS 114 compact rectangles with shifted-source inputs")

# Verify the logarithmic derivatives supplied by stats / two_boxes.point,
# at arbitrary moments, independently of the actual input intervals.
from flint import fmpq
class Quot:
    def __init__(self,N,D=1):
        self.N,self.D=N,D
    def __add__(self,o):
        o=quot(o)
        return Quot(self.N*o.D+self.D*o.N,self.D*o.D)
    __radd__=__add__
    def __neg__(self):return Quot(-self.N,self.D)
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        o=quot(o)
        return Quot(self.N*o.N,self.D*o.D)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=quot(o)
        return Quot(self.N*o.D,self.D*o.N)
    def __rtruediv__(self,o):return quot(o)/self
    def __eq__(self,o):
        o=quot(o)
        return self.N*o.D==o.N*self.D
def quot(t):return t if isinstance(t,Quot) else Quot(t)
def expression(node,g):
    if isinstance(node,ast.BinOp):
        op={ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul,ast.Div:operator.truediv}[type(node.op)]
        return op(expression(node.left,g),expression(node.right,g))
    if isinstance(node,ast.Name):return g[node.id]
    if isinstance(node,ast.Constant):return quot(fmpq(node.value))
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return -expression(node.operand,g)
    raise ValueError(ast.dump(node))
def func(file,name):
    return next(n for n in ast.parse(file.read_text()).body if isinstance(n,ast.FunctionDef) and n.name==name)
def bind(g,fn,names):
    for key in names.split():g[key]=expression(rhs(fn.body,key),g)
d,R1,R2,R3,R4,B=map(quot,fmpq_mpoly_ctx.get(["d","r1","r2","r3","r4","b"]).gens())
R=[1,R1,R2,R3,R4]
half=quot(fmpq(1,2))
D=d*d/4-1-R2
dd=lambda j:(R[j+2]-(j+R2)*R[j])/d
dl=lambda j:(j*R[j-1]-R[j+1]+R1*R[j])/d
Dd,Db=d/2-dd(2),-dl(2)
g=dict(d=d,R1=R1,R2=R2,R3=R3,R4=R4,half=half)
pfn=func(root/"checks/two_boxes.py","point")
pfn.body=[n for n in pfn.body if not (isinstance(n,ast.Assign) and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and n.value.func.id=="cap")]
bind(g,pfn,"D M N td tb Dd Db k p um un")
assert g['td']==dd(1) and g['tb']==dl(1) and g['Dd']==Dd and g['Db']==Db
assert g['k']==d/4-R2/d-Dd/D and g['p']==half-R1/d+Db/D
sfn=func(phy/"measurements.py","stats")
gs=dict(d=d,B=B,T=B*R1,U=B*R2,V=B*R3,W=B*R4,half=half)
bind(gs,sfn,'Q a b')
assert gs['Q']==B*D and gs['a']-d/4==-g['k'] and gs['b']+half==g['p']
body=next(n for n in sfn.body if isinstance(n,ast.For))
tup=body.body[-1].value.args[0]
for j in [-1,1]:
    gs['j']=j
    gs['A']=expression(rhs(body.body,"A"),gs)
    N=d/2+j*R1
    expected=[N/D,(half+j*dd(1))/N-Dd/D,j*dl(1)/N-Db/D]
    val=[expression(n,gs) for n in tup.elts]
    logder=[expression(n,g) for n in pfn.body[-1].value.elts[(4 if j<0 else 6):][:2]]
    assert val[0]==g["um" if j<0 else "un"]==expected[0]
    assert all(w==z and v==val[0]*z for v,w,z in zip(val[1:],logder,expected[1:],strict=True))
print("PASS exact point pressure and both price ratios with both gradients")

# Reconstruct the continuation bounds from the common majorizing measure.
# Deliberately use the weaker printed decay for s=4.60.
from flint import arb_poly
from math import factorial
ctx.prec=192
s=r('4.60')
h=r('.364')
V=r('.005')
B0=(V/2).exp()
M=lambda t:1+V/h**2*((t*h).exp()-1-t*h)
y=arb_poly([0,1])
for l,b,E,limit0,limit1 in [('5.27','9','8.7',('11.88','5.01','1.89'),('4.70e-5','2.40e-5','6.90e-6')),
                            ('6.6','8.2','8',('5.315','3.335','1.673'),('1.26e-7','8.69e-8','3.76e-8'))]:
    l,b,E=map(r,(l,b,E))
    u,t,c0=1/l,h/l,r('.5')-E/l**2
    j=r('.25')-u**2-(E**2+arb.pi()**2)*u**4
    assert c0>0 and j>0 and l>s+h and l**2>2*E and 1/l-s+b/4<0
    f=lambda p:((p+t)**2+u**2).sqrt()
    S=f(c0)+f(1-c0)+t
    for gap,limits in ((False,limit0),(True,limit1)):
        if gap:
            z=s*u+y
            X=u*((s+h)**2+1).sqrt()+t+y
            Y=((1-(s-h)/b)**2+u**2).sqrt()+t+y
            W=((1+t)**2+u**2).sqrt()
            T=(1+t+z)*(X*W+u**2)+(1+2*t)*(X*Y+u**2)
            L=B0*((1+z)*W+(1+t)*Y+t*X)*(1/c0)
            R=2*B0*((1+t)*X+2*t*Y+z*W)
            C=B0*M(s)*l/(arb.pi()/2).sqrt()*(-s*l+E+(arb.pi()/l)**2/2+(l/2-E/l)**2/2).exp()
            G=(s-h)*l
        else:
            T=(1+t+y)*((S/2+y)**2+u**2)+(1+2*t)*(((S+t)/2+y)**2+u**2)
            L=B0*((1+y)*(f(c0)+y)+(1+t)*(f(c0)+t+y)+t*(f(1-c0)+t+y))*(1/c0)
            R=2*B0*((1+3*t)*(f(r('.5'))+t+y)+y*(f(r('.5'))+y))
            C=B0*M(b/2+E/b)
            G=c0*l**2-h*l
        assert G>0
        values=[max((C*P[k]*factorial(k)/G**k).upper() for k in range(P.degree()+1)) for P in [T*(1/j),L,R]]
        assert all(v<r(w) for v,w in zip(values,limits,strict=True))
        print("PASS independent ray bounds",l.str(4),gap,*[v.str(11) for v in values])

# Conditional transfer to the fourth endpoint. Check the two implication
# boxes separately. The later one cannot be used before the return.
a,c,t,s0,s1,zeta,p,N,eps=map(r,('.04','.08','.219','.03112','.03212','4.1464','.0185','.000087','1e-7'))
for name,values in [('initial',('.2152','.2164','.3586','.3605','.00042','3.946','4.611','.001696')),
                    ('return',('.2156','.2160','.359','.36002','.00035','4.1334','4.1594','.001292'))]:
    H0,H1,r0,r1,v,l,b,limit=map(r,values)
    assert l+(H0-N)/c>0 and r0-s1*(b+(H1+N)/c)>0
    assert H1*r1+v+eps<r('.079')
    def lower(z):
        return H0*r0-eps-a*s1*(z+(H0+N)/c)**2-p+c*t*(z-zeta)
    # Upper by completing the square, including distance to the interval.
    y=t/s0-(H1-N)/c
    dist=(l-y).max(y-b).max(r(0))
    upper=H1*r1+v+eps-p-a*s0*dist**2+a*t**2/s0-t*(H1-N)-c*t*zeta
    low=lower(l).min(lower(b))
    assert -limit<low<upper<limit
    if name=='initial':
        assert low+p-c*t*(b-zeta)>r('.00824') and upper+p-c*t*(l-zeta)<r('.025')
    print('PASS conditional fourth endpoint',name,low.str(11),upper.str(11))
