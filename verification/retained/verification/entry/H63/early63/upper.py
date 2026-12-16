"""Separated curvature. With slot guard and python-flint, no imported benchmark code."""
import os
from math import comb
from fractions import Fraction as F
from functools import lru_cache
from flint import arb as A, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=320
def a(v):return A(str(v))
def phi(z):return (-z*z/2).exp()/(2*A.pi()).sqrt()
def Q(z):return (z/A(2).sqrt()).erfc()/2
def logistic(k,b,z):return k/(1+(k*(b-z)).exp())
def size(v):return v.str(10)
th=a(".27")
o=A(0)
one=A(1)
p0=phi(o)
R=1-Q(one)

# 1/(1+x) approx. by 2/3 sum((1-2x)/3)^j, error relative at most 3^-N.
N=34
P=[sum(F(2*(-2)**j*comb(i,j),3**(i+1)) for i in range(j,N)) for j in range(N)]
S=[sum((P[j]*P[i-j] for j in range(max(0,i-N+1),min(i+1,N))),F(0)) for i in range(2*N-1)]
def rat(v):return A(v.numerator)/v.denominator
P,S=[list(map(rat,v))for v in (P,S)]
eps=one/(3**N)
def ray(lower,b,h,r):
    # + upper: exp(r(b-z)); - lower: exp(r(z-b)).
    w= -r if lower else r
    tail=Q(-h-w) if lower else Q(h+w)
    edge=(-1 if lower else 1)*phi(h)*(w*(b-h)).exp()
    m=[(w*b+w*w/2).exp()*tail]
    for j in range(1,4):
        m.append(h**(j-1)*edge-w*m[-1]+((j-1)*m[-2] if j>1 else o))
    return m
@lru_cache(None)
def moments(kstr,bstr,hstr):
    k,b,h=map(a,(kstr,bstr,hstr))
    assert h>=0
    I=[o]*4; J=[o]*4
    t=b.max(h)
    for i in range(2*N+1):
        u=ray(False,b,t,i*k)
        if b>h:
            q=ray(True,b,b,i*k)
            w=ray(True,b,h,i*k)
        else:
            assert b<=h or bstr==hstr
            q=w=[o]*4
        for j in range(4):
            if i<N:I[j]+=P[i]*u[j]
            if 1<=i<=N:I[j]+=P[i-1]*(q[j]-w[j])
            if i<len(S):J[j]+=S[i]*u[j]
            if 2<=i<=len(S)+1:J[j]+=S[i-2]*(q[j]-w[j])
    err=A(1,eps)
    M=[k*v/err for v in I]; U=[k*k*v/(err*err) for v in J]
    assert min(M+U)>0 and max(x.rad().upper() for x in M+U)<a('1e-10')
    return M,U

def tail(k,b,h,d,delta):
    kk,bb,z=map(a,(k,b,h))
    assert z>a('1.55') and a('.36')*(phi(z)-z*Q(z))<a('.01')
    assert logistic(kk,bb,z)>d+2*z/(z*z-delta)
    m,v=moments(k,b,h)
    return v[0]-2*d*m[0]+d*d*Q(z)

def direct(k,w,delta,d,b):
    # value by original quadratic; derivative from signed-polynomial representation
    K,W,B=map(a,(k,w,b))
    M,U=moments(k,b,'0')
    value=U[2]-delta*U[0]-4*M[1]-2*d*(M[2]-delta*M[0])
    V=[u-K*m for u,m in zip(U,M)]
    slope=(K-2*d)*(V[2]-delta*V[0])-V[3]-(2-delta)*V[1]
    y=logistic(K,B,o)
    if delta:
        m,u=moments(k,b,'1')
        value+=2*(W+d)*(M[2]-M[0]-m[2]+m[0])
        slope+=2*(W+d)*(V[2]-V[0]-(u[2]-K*m[2])+(u[0]-K*m[0]))
        slope-=p0*y*(y-K)
    return value,slope

def rootcheck(k,w,delta,d,B,root,legacy=False):
    global mind
    left,_=direct(k,w,delta,d,B)
    if root is None:
        assert not delta and (a(k)-2*d)**2<8
        return left
    step=F(1,4000 if legacy else 2000)
    l,r=[str(F(root,100000 if legacy else 10000)+x*step) for x in [-1,1]]
    # Exact rational strings in Arb
    assert a(l)>a(B)
    x,dx=direct(k,w,delta,d,l)
    y,dy=direct(k,w,delta,d,r)
    assert dx<0 and dy>0
    mind=mind.min(dy).min(-dx)
    return left.min(x.min(y)-(100 if legacy else 60)*rat(step)**2)

def debit(K,W,B,delta):
    y=K*(-K*B).exp()
    return W*y*(-2*K/W).exp()+delta*p0*y*(y/2+2*W)/K

mind=one
def broad(k,b,p,dset):
    w='1.20'; K,W,B=map(a,(k,w,b))
    x=a('1.22')
    assert th*x*x<4*Q(x) and 2/x+W<K
    U=W+(th/Q(one)).sqrt()
    assert U<K and (2*th).sqrt()+2*p0*U/(K-U)*(-K).exp()<a('.77')
    stage1=tail(k,'1.5','1.56',a('.78'),0)
    assert stage1>th
    ph=a(p); gamma=p0*(-K/2).exp()/R
    assert B>a('1.5') and ph>one and logistic(K,B,ph)>a('.78')+2/ph
    assert a('.36')*(phi(ph)-ph*Q(ph))<a('.01')
    M,V=moments(k,b,p)
    off=gamma+a('.01')
    stage2=V[0]-2*off*M[0]+off*off*Q(ph)-(M[0]-off*Q(ph))**2/(R+Q(ph))
    assert stage2>th
    dmax=(th/R).sqrt()+p0*(K*(1-B)).exp()/R
    assert dmax<a('.60')
    cost=debit(K,W,B,0)
    vals=[]
    for d,root in dset:
        z=A(d)/100
        v=rootcheck(k,w,0,z,b,root)+a('.79')*z*z-cost
        vals.append(v)
    assert dset[0][0]==0 and dset[-1][0]==60
    bottom=one
    for j,(l,r) in enumerate(zip(vals,vals[1:])):
        h=A(dset[j+1][0]-dset[j][0])/100
        assert h>0
        bottom=bottom.min(l.min(r)-a('.79')*h*h/4)
    total=bottom+vals[0]
    print('broad',k,'stage 1,2,dmax',size(stage1),size(stage2),size(dmax),'endpoints',list(map(size,vals)),'total',size(total))
    assert vals[0]<0 and bottom<0
    return -total

b0=broad('3.8','1.78','1.83',[(0,37884),(40,20276),(60,None)])
b1=broad('4','1.82','1.87',[(0,40894),(15,35386),(40,25645),(60,None)])
b2=broad('4.25','1.90','1.95',[(0,44429),(4,42981),(10,40857),(22,36693),(45,28461),(60,21837)])
assert b0<a('.15') and b1<a('.007') and b2<a('.001')

def narrow(k,w,r0,r1):
    b='1.80'; K,W,B=map(a,(k,w,b)); x=a('1.5')
    assert th<a('2.4')**2*Q(x) and a('2.4')+W<K
    t=tail(k,b,b,W,1)
    assert t>th
    c=debit(K,W,B,1)
    v=rootcheck(k,w,1,o,b,r0)-c
    u=rootcheck(k,w,1,W,b,r1)-c
    print('narrow',k,w,'tail',size(t),'endpoints',size(v),size(u),'total',size(v+u))
    assert v<0 and u<0
    return -v-u
n0=narrow('4.5','.45',46804,29683)
n1=narrow('4.5','.40',46804,32009)
n2=narrow('4.7','.40',49564,35664)
n3=narrow('5','.55',53510,35250)
print('least derivative sign margin',size(mind))
assert n0<a('.019') and n1<a('.0111') and n2<a('.0044') and n3<a('.005')
print('PASS logistic')


def derive(w0,g,h,target,cc):
    W,G,H,goal,C0=map(a,(w0,g,h,target,cc));w=W
    assert G-W*W/(4*G)>a('3.8' if cc=='.15' else '4')
    for j in range(18):
        if j: assert w<W
        c=2-w*w+w**4/8-a('.27')-C0
        if j:
            v=w*w/12
            d=2-(4+2*w*w)*v*(v/2+w*w).exp()
            c=c.max(d-a('.27')-C0)
            if w<a('.45') and G-w*w/(4*G)>a('4.50'):
                C=a('.019')
                if w<a('.40'):
                    C=a('.0044') if G-w*w/(4*G)>a('4.70') else a('.0111')
                c=c.max(d-C)
        assert c>0
        L=a('.08')/(a('.08')+c)
        w=L*H

        if L<goal:break
    print('domain',w0,g,h,'after',j+1,'passes',L.str(11),'width',w.str(11))
    assert L<goal
derive('.85','3.90','8.40','.053','.15')
derive('1.20','4.10','9.30','.053','.007')
derive('1.20','4.10','8.40','.04619','.007')
derive('1.20','4.52','8.68','.039573','.007')
derive('1.20','4.72','9.30','.039609','.007')

def transfer():
    assert F('8.38')<F('8.68') and F('4.94')>F('4.52') and 2*F('.59')<F('1.20')
    for desc in ('.43 4 .10 4.30 4.53 .85 3.90 4.10','.59 4.15 .11 4.59 4.75 1.20 4.10 4.52',
                 '.59 4.15 .135 4.67 4.78 1.20 4.10 4.52'):
        i,r,l,t0,t1,w,g,h=map(F,desc.split())
        assert i+r*l<=w and r+F('4.19')<F('8.40')
        assert t0-l*r>=g and t1-F('.053')*r>=h
    assert F('5.1')-F('.04619')*4>F('4.52')
    assert F('5.1')-F('.039573')*F('4.15')>F('4.92')
    print('PASS A-C under stated trace hypotheses')
transfer()
