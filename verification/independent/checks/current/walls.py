"""Additional independent Arb checks for current/sections/sites.tex and gaps.tex.
The normal harmonic cost is the exterior overlap in log odds. The relative
lattice loss is bounded here for d >= 1.5 (see report). For each interval
in d fix the largest r, then take the lesser endpoint using log concavity.
Only standard Gaussian functions and Arb are used.
"""
from flint import arb as R,ctx
assert __debug__
ctx.prec=145
phi0=1/(2*R.pi()).sqrt()
def phi(x): return phi0*(-x*x/2).exp()
def Q(x): return (x/R(2).sqrt()).erfc()/2
for lam,bound in [('2','.62'),('3','1.031'),('3.5','1.149'),('4','1.24')]:
    z=(R(lam)-1).sqrt()
    c=4*z*Q(z)/phi(z)-2
    print('c',lam,c.str(15))
    assert c>R(bound)
u=R('.62')
assert R('.31')-R('.2')*u.cos()+u.sin()**2>R('.48')
assert R('.5')-R('.375')*R('1.8')+R('.0375')*R('1.8')**3-9*R('1.8')**5/4480>R('.005')
assert R('.048').exp()*(1+R(1)/1365)<R('1.05')
h=R('.5')
z=R('2.65')
debit=2*((z/R('1.5'))**2/2).exp()/(z/2).cos()/((2*R.pi()*z/h).exp()-1)
assert debit<R('2e-13')
wt=[h/(2*(h*j/2).cosh()) for j in range(81)]
def f(x,L):
    # Unnormalized density ratio exp(L). phi((u+L)/d) by a geometric recurrence.
    r=L/x
    d=h/x
    p=q=phi(r)
    a,b=(-(r+d/2)*d).exp(),((r-d/2)*d).exp()
    c=(-d*d).exp()
    s=p*wt[0]
    for w in wt[1:]:
        p*=a
        q*=b
        a*=c
        b*=c
        s+=w*(p+q)
    return (s*x*(L/2-x*x/8).exp()/(1+debit)).lower()
def test(w):
    start,end=(3750,6390) if w else (1500,6000)
    margins=[]
    for j in range(start,end):
        l,u=R(j)/1000,R(j+1)/1000
        if w:
            r=(5-l*l/4).exp()/6
            L=(6*(1+r)).log()
            goal=R('2.30')-R('.36')*l
        else:
            L=r=R(0)
            goal=R('.688') if j<3600 else R('.476') if j<4200 else R(0)
            if 1800<=j<2000: goal=R('.82')
            if j>=2000: goal=max(goal,min(R('.82'),R('1.984')-R('.36')*l))
            if j>=4200: goal=max(goal,R('.34')+l*(R('4.40')-l)/25)
        margin=min(f(l,L),f(u,L))/(1+r)-goal
        assert margin>0,(w,j,margin)
        margins.append((margin.lower(),j))
    m,k=min(margins)
    print('weighted' if w else 'unweighted', 'minimum surplus',m.str(14),'start in thousandths',k)
test(False)
test(True)
print("PASS binary walls")
