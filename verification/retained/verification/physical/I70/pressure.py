"""Direct coefficient check for all high-displacement exclusions used in the
value argument. Integer arithmetic only. No sampled-node basis conversion.
No reliance on the second B rectangle or on the seventh group.
"""
from bounds import *
from math import comb

def ceiling_many(x):
    # return a rigorous lower endpoint for the smallest member
    return I(min(v.l for v in x),min(v.l for v in x))
def display(x):return str(x.l//10**(places-9))+" * 1e-9"

# Contact exclusions below .30 need no numerics beyond the profile.
# Single-observation argument on [.65,5.45] and short curvature on [.30,.65].
V,w,h,r=row('.000581 .367 .30 3e-7')
assert (exp(R('4.2')*w)-1)/w<12 and R('4.2')+R('.0241')/2<12
assert exp(V/2)*(12*V+r*R('5.2')*exp('8.82'))<R('.03')
assert 1-Q('3.55')>R('.9') and Q('1.25')>R('.08')
for x,m in [row('.65 .9'),row('5.45 .08')]:
    assert R('.01704')+R('.38264')*x<m*(x-R('.03'))**2
x=R('.65')
assert R('.01704')+R('.38264')*x-R('.04')*x*x<R('.25')
assert R('.1102')+R('.354')*R('.05')+R('2.95')*R('.05')**2/2<R('.132')
assert R('.08')*(R('4.783')-R('.30'))<R('.359')<R('.469')

# Negative part outside the tested Gaussian strip. Integrate the polynomial
# on the last adverse ray by Gaussian moments.
for tau in row('.1 .2'):
    b=1/tau
    v=[q(5*b),phi(b)]
    for j in (2,3):v.append((j-1)*v[j-2]+b**(j-1)*phi(b))
    n=(1+tau**2+3*tau**4+15*tau**6/(1-16*tau**2)+Q(4))*tau**2
    n+=2*tau*(20*Q(4)+2*phi(4))
    n+=sum(c*(tau*v[i+1]-v[i]) for i,c in enumerate([400,80,4]))
    assert n<R('1.075')*tau**2
assert q('50.98')-q('51.98')>R('1e-26') and 121-2*log('1e-26')<400
for w,V,u,x,r,h,eps in [row('.347 .000817 .0313 7 .000035 .65 .05'),row('.367 .000581 .0241 8 3e-7 .30 .03')]:
    slope=(exp(x*w)-1)/w
    assert x+u/2<slope
    assert V/2+log(1+r)<R('.001')
    assert exp(V/2)*(V*slope+r*h*exp(x*h))<eps
assert R('.047')*R('5.10')<R('.240') and R('.047')*R('4.40')<R('.207')
print("PASS local displacement, prefix and adverse-tail bounds")

# Direct polynomials in r on [0,1], increasing order. Produce Bernstein
# control ordinates via r^j = sum_{k>=j} binom(k,j)/binom(4,j) B_{k,4}.
class P:
    def __init__(self,*c):
        self.c=tuple(map(R,c))
    def __add__(self,u):
        u=poly(u)
        return P(*(self[j]+u[j] for j in range(max(len(self.c),len(u.c)))))
    def __neg__(self):return P(*(-x for x in self.c))
    def __sub__(self,u):return self+(-u)
    def __getitem__(self,j):return self.c[j] if j<len(self.c) else R(0)
    def __mul__(self,u):
        u=poly(u)
        return P(*(sum(self[j]*u[k-j] for j in range(k+1)) for k in range(len(self.c)+len(u.c)-1)))
    def bernstein(self):
        assert len(self.c)<=5
        return [sum(self[j]*comb(k,j)/comb(4,j) for j in range(k+1)) for k in range(5)]
def poly(c):return c if isinstance(c,P) else P(c)
def logit(b):return log(b)-log(1-b)
def primitive(y,c):
    # Integral from 0 to y of 2(b-c) logit(b), extended to y=1.
    if y.l==y.h==one:return R(1)
    return (y*y-2*c*y)*log(y)+(1-y)*(1+y-2*c)*log(1-y)+y
configs={'A':row('35.894 31.979 3.75 4.85 .092 0 0 .05'),
         'B':row('44.60852 40.37172 4.15 4.775 .1115 .25 0 .03'),
         'C':row('43.98 40.52 2.20 4.15 .155 0 .240 .207')}
cut=R('5.4')
def check_piece(name,zlo,zhi,cap,params):
    o,ell,z0,z1,p,c,d,e=configs[name]
    left,right,anchor,tau,b0,Y=params
    assert left<=anchor<=right and 1<Y<cut
    assert Y*(left-e)*b0>1 and (left-e)*b0>2*tau
    if name=='A':assert right-Y<=7
    if name=='B':assert right-Y<=8
    if name=='C':assert left+(d-e)/2>=cut
    B=log(q(ell)/q(o+zhi))-R('.001')
    slope=gamma(o+zhi)/q(o+zhi)
    base=B+slope*(z0-zhi)
    assert base>R('9.8')
    if name=='C':assert log(1-q(o+z0)/q(ell))>R('-.001')
    l0=logit(b0)
    A=anchor+d
    g=tau/(left-e)
    t=P(left,right-left)
    D=t+d
    u=t-e
    mass=u*u
    loss=mass*(Q(cut)+tau*phi(cut))+R('1.075')*tau*tau
    # Sum of all level tangents before subtracting the common arm.
    total=P(0)
    weights=P(0)
    l=R(0)
    for j in range(11):
        h=b0+(1-b0)*j/10
        width=h-l
        assert width>0 and h+l>2*g
        beta=l0 if j==0 else (primitive(h,g)-primitive(l,g))/(width*(h+l-2*g))
        H=bigger(A/2+(beta-B)/A,Y+(beta-l0)/A)
        assert H>1
        W=mass*(width*(h+l))
        K=W-u*(2*tau*width)
        F=W*tau
        a0=phi(H)
        wgt=(K+F*H)*a0
        total+=D*(K*Q(H)+F*a0)+(D*H-beta)*wgt
        weights+=wgt
        l=h
    assert l.l==l.h==one
    ans=[]
    for z in [t-R('3.46') if zlo is None else P(zlo),P(zhi)]:
        price=(P('.27') if cap else (t-c)*(z*2-t-c)*R('.04')+p)+(t-z)*(R('.08')*tau)
        for arm in [D*Y-l0,D*D*R('.5')-B-(z-zhi)*slope]:
            raw=total-weights*arm-D*(price+loss)
            for coeff in raw.bernstein():
                assert coeff>R('.00488')*(right+d), (name,left,coeff)
                ans.append(coeff/(right+d))
    assert len(ans)==20
    return ans
first=[row('5.45 6.60 6.35 .20 .17 1.20'),row('6.60 7.60 7.60 .20 .10 1.65')]
end=[row('7.60 8.40 8.40 .10 .08 1.70')]
cases=[
    ('A','3.75','4.20',False,first+end+[row('8.40 8.70 8.40 .10 .08 1.71')]),
    ('A','4.20','4.85',False,first+[row('7.60 7.87 7.87 .20 .10 1.65')]),
    ('A','4.20','4.32',False,[row('7.87 8.10 8.10 .20 .10 1.65')]),
    ('A','4.32','4.85',True,[row('7.87 8.10 8.10 .20 .10 1.65')]),
    ('A',None,'4.85',True,[row('7.87 8.31 8.31 .20 .10 1.65')]),
    ('B','4.15','4.775',False,first+[row('7.60 8.95 8.95 .10 .08 1.70'),row('8.95 9.25 9.25 .10 .08 1.70'),row('9.25 9.60 9.37 .10 .08 1.70')]),
    ('C','2.20','4.15',False,first+end+[row('8.40 8.80 8.40 .10 .08 1.71')])]
count=0
for name,z,Z,cap,pieces in cases:
    ans=[]
    for j,data in enumerate(pieces):
        if j:assert pieces[j-1][1].l==data[0].h
        ans+=check_piece(name,None if z is None else R(z),R(Z),cap,data)
    count+=len(ans)
    print(name,z or 't-3.46',Z,"count",len(ans),"scaled lower >=",display(ceiling_many(ans)))
assert count==380
for name,last,zmax in [('A','8.70','4.20'),('B','9.60','4.775'),('C','8.80','4.15')]:
    o,ell,z0,z1,p,c,d,e=configs[name]
    t,z=R(last),R(zmax)
    assert t>z and p+R('.04')*(t-c)*(2*z-t-c)<0
    assert p+R('.04')*(z1-c)**2<R('1.05')
for y,t,T in [row('.80 3.16 4.70'),row('1.35 4.70 5.45')]:
    for x in (t,T):
        d=x+R('.25')
        w=(x-R('.207'))/(1+exp(d*d/2-d*y-R('9.8')))
        assert w*y>1 and w*w*Q(y)>R('1.05')
print("PASS every required Bernstein ordinate, movement ends and low-displacement comparisons")
