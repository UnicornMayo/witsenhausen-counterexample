"""H59. Whole-row proof for all preliminary displacements and radii.

The ten input rows agree with the table in the entry supplement.
No subdivision in the displacement t or the source radius r is made.
"""
from flint import arb as A, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec = 256

def a(x): return x if isinstance(x,A) else A(str(x))
def Q(x): return (x/A(2).sqrt()).erfc()/2
def phi(x): return (-x*x/2).exp()/(2*A.pi()).sqrt()
def q(x): return Q(x/5)
def g(x): return phi(x/5)/5
def logit(x): return (x/(1-x)).log()
def J(x): return A(1) if x==1 else x*x*x.log()+(1-x*x)*(1-x).log()+x
def F(x): return A(0) if x==1 else x*x.log()+(1-x)*(1-x).log()
def show(*args):
    print(*[x.str(12) if isinstance(x,A) else x for x in args],flush=True)

def negative():
    # The omitted signed contribution at tau=1/5.
    tau=a('.2')
    assert g(a('31.86'))>a('1e-11')
    assert 2*A(10).log()*11+a('7.6')**2<14**2
    h=A(4)
    integral=tau*tau*(1+tau**2+3*tau**4+15*tau**6/(1-tau*tau*h*h)+Q(h))
    integral+=2*tau*(14*Q(h)+2*phi(h))
    d=A(5)
    moments=[Q(d),phi(d),Q(d)+d*phi(d),(2+d*d)*phi(d)]
    integral+=sum(c*(tau*moments[i+1]-moments[i]) for i,c in enumerate([196,56,4]))
    assert integral<a('.043')
    assert a('.17')+a('.04')*a('6.40')*(2*a('2.85')-a('6.40'))<0
    assert a('1.025')*(1-a('.22')**2/2)>1
    show('signed remainder upper',integral)

# Names, m0, c, p, L, l, T, R, and radius-row tangent location if applicable.
rows="""A  7.50 2.38 .11 .100 3.16 4.30 4.00
A' 7.50 2.38 .11 .053 4.30 4.53 4.00
B  10.40 2.38 .13 .110 3.16 4.59 4.15
B' 10.40 2.38 .13 .053 4.59 4.75 4.15
C  11.65 2.08 .17 .135 3.16 4.67 4.15
C' 11.65 2.08 .17 .053 4.67 4.78 4.15
D  15.20 2.08 .17 .135 3.16 4.96 4.40
1  7.50 2.38 .11 .047 4.53 6.40 2.75 5.44
2  10.40 2.08 .17 .040 4.75 6.40 2.75 5.60
3  18.05 2.28 .17 .135 4.96 6.40 2.85 5.95"""

def prove(line):
    name,*s=line.split()
    m,c,p,L,l,T,R=map(a,s[:7])
    signed=len(s)==7
    tau=a('.20') if signed else a(0)
    tangent=T if signed else a(s[7])
    r0=a('2.20')
    assert l<T and r0<R
    first=4 if l<4 else 2
    v=A(first)/10
    # Uniform likelihood and conditional mean bounds for this row.
    M=q(m-c)-q(m+r0)
    delta=L*(m*(q(m-c)-q(m))-25*(g(m-c)-g(m)))/M
    V=L*L*((25+m*m)*(q(m-c)-q(m+R))
             +25*((-m-c)*g(m-c)+(m-R)*g(m+R)))/M
    B=(q(m-c)/q(m+R)-1).log()-(V-delta**2).max(0)/2
    lam=g(m+R)/q(m+R)/(1-q(m+r0)/q(m-c))
    assert delta>0 and M>0 and V>0 and lam>0 and B-lam*(R-r0)>0
    assert (T+delta)/2<l and logit(v)<0
    def report_point(t): return (t-delta)/2+(B-logit(v))/(t+delta)
    x=report_point(l).max(report_point(T))
    h=m-25*x*L
    k=(a('12.5')*(x*L)**2-m*x*L).exp()
    P=k*(q(h)-q(h+R))
    eps=a('1.025')*L*(25*k*(g(h)-g(h+R))-h*P)/(P+q(m-c)-q(m))
    assert x>0 and 0<eps<a('.22') and x*eps<1
    assert (L*c+eps)*(-x*L*c-(L*c)**2/2).exp()>eps
    u0=l-eps
    Y=1/(u0*v)
    assert u0*v>2*tau and l*u0>2 and a('.8')<Y<l
    debit=u0*u0*(Q(l)+tau*phi(l))+(a('.043') if signed else a(0))
    def cost(t,r):
        return p+(t*(2*r-t)+2*tau*(t-r))/25+debit
    def threshold(t,r,beta):
        D=t+delta
        return (D/2+(beta-B+lam*(R-r))/D).max(Y+(beta-logit(v))/D)
    # Means are frozen using the smallest conditional error bound u0.
    cells=[]
    Cstar=A(0)
    for j in [0]+list(range(first,10)):
        x=A(j)/10
        y=A(j+1)/10 if j else v
        w=y*y-x*x
        b=2*tau*(y-x)
        k0=w-b/u0
        assert k0>0 and tau*w<a('.4')*k0
        if j:
            beta=(J(y)-J(x)-2*tau*(F(y)-F(x))/u0)/k0
            assert beta>logit(v)
        else:
            beta=logit(v)
        z=threshold(tangent,R,beta)
        assert z>a('.8')
        cells.append((w,b,beta,z))
        Cstar+=phi(z)*((delta+eps)*w*(1+tau*z)+b)*(beta-logit(v))
    coeff=cost(eps,r0).min(cost(eps,R))-Cstar
    assert coeff>a('.053')
    def margin(t,r):
        u=t-eps
        lower=A(0)
        for w,b,beta,z in cells:
            k=w-b/u
            lower+=k*Q(z)+tau*w*phi(z)-phi(z)*(k+tau*w*z)*(threshold(t,r,beta)-z)
        return u*u*lower-cost(t,r)
    margins=[margin(t,r) for t in (l,T) for r in (r0,R)]
    floor=dict(zip(("A","A'","B","B'","C","C'","D","1","2","3"),
                   (".0322",".0226",".0589",".1002",".0027",".1146",
                    ".0207",".0105",".0025",".0731"),strict=True))
    assert all(z>a(floor[name]) for z in margins)
    show('row',name,'curvature slack',coeff,'corner gains',*margins)
    return min(z.lower() for z in margins)

if __name__=='__main__':
    negative()
    least=min(prove(line) for line in rows.splitlines())
    assert least>a('.00259')
    show('PASS four corners on each of ten entire rows. Minimum gain',least)
