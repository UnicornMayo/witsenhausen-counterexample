"""Full-contour test and direct L2 normal-equation bound, no phase subdivision."""
from price67 import *
from model67 import rat

def envelope(n):
    p=Q(128)
    B=rat('.000247')
    U,H=B*(p+1/p)/2,B*(p-1/p)/2
    cuts,actions=phase_model(n)
    def rad(f,x):return sum(abs(z)*x**i for i,z in enumerate(f.coeffs()))
    def v(f):return rad(f,U)
    def im(f):return H*v(f.derivative())
    def lo(f):return 2*f[0]-v(f)  # called only with positive constant
    lens=[y-x for x,y in zip(cuts,cuts[1:])]
    steps=[y[0]-x[0] for x,y in zip(actions,actions[1:])]
    arc=max(sum(rad(f,B)*5**k for k,f in enumerate(t) if k) for t in actions)
    assert arc<1
    assert max(map(v,cuts))<49 and max(map(im,cuts))<rat('.03')
    assert min(map(lo,lens))>rat('6.5') and max(map(v,lens))<rat('8.6') and max(map(im,lens))<rat('.03')
    assert min(map(lo,steps))>rat('6.48') and max(map(v,steps))<rat('8.8') and max(map(im,steps))<rat('.03')
    ms=[];ns=[];re=[];remin=[];di=[]
    for i,t in enumerate(actions):
        sz=sum(v(f) for f in t[1:])
        ix=sum(im(f) for f in t[1:])
        assert sz<rat('.15') and ix<rat('.002')
        assert v(t[0])+sz<45 and im(t[0])+ix<rat('.03')
        re.append(sum(v(f)*k*k for k,f in enumerate(t)))
        remin.append(lo(t[1])-sum(v(f)*k*k for k,f in enumerate(t) if k>1))
        di.append(sum(im(f)*k*k for k,f in enumerate(t)))
        X=max(map(v,cuts[i:i+2]))
        Y=max(map(im,cuts[i:i+2]))
        h=lens[i]
        w=im(h)/lo(h)+(X*im(h)+Y*v(h))/25
        ms.append(w)
        for j in (i-1,i):
            if j<0 or j>=len(steps):continue
            r=steps[j]
            ns.append(w+v(r)*im(r)/2+v(r)*ix+sz*(im(r)+ix))
    data=[arc,min(map(lo,steps)),max(ms),max(ns),min(remin),max(re),max(di)]
    print('orbit',n,'arc gap mass angle slope-low slope-abs slope-imag',*[A(x).str(10) for x in data],flush=True)
    assert max(ms)<rat('.1') and max(ns)<rat('.3')
    assert min(remin)>rat('.08') and max(re)<rat('.20') and max(di)<rat('.004')
    return p

def constants():
    r=A('.15');h=A('.002');s=A('.03');L=A('8.6');H=A('.03')
    M=A('6.48')
    assert M-2*r>6 and L+H<9
    assert ((L+H)/A('6.5')).log()+(2*49*L+s**2)/50<A('17.2')
    assert ((M-r)**2-r**2-(2*H+h)**2)/2-A('17.2')>A('2.7')
    eps=1/((A('2.7')).exp()-1)
    assert A('.1').cos()>A('.9')
    assert (L*49+H*s)/50+r*A('.2')+h*A('.004')<9
    assert A('.1')+r*h+113*h<A('.33')
    assert A('.33').cos()-A('.004')/A('.08')>A('.88')
    assert (A('.88')-eps)/(1+eps)>A('.7')
    assert 45/A('.7')<65
    assert gamma(A(0))*(s*s/50).exp()<A('.09')
    assert 13*9*A('.09')<11 and A('.09')<6*a
    assert 1+(H/M)**2<A('1.01')**2
    W=A('1.01')*(2*s*s).exp()
    assert W<A('1.02')
    price=W*110**2+a*94**2+2*a*9*94
    force=W*(2*110+A('1.06')*110**2)+2*a*94
    assert price<A('2e4') and force<A('2e4')
    assert 11*price<A('1e6') and 11*force**2<A('1e10') and 12*(2*price/A('.9'))**2<A('1e11')
    assert A('1e6')+345*A('1e10')+32*A('1e11')<A('1e13')
    assert ((A('.27')*(A('4.40')+r)).cos()-eps)/(1+eps)>A('.2')
    assert 45*5==225 and 45**2/A('.2')+225**2<61000
    print('PASS full complex contour, two infinite rays, strip and energy majorants')
def real():
    q=38;n=13
    L=A('4.5');X=A(49)
    assert X+L*A('2.6')<61 and L*A('2.4')<11
    assert gamma(A(0))*(A(121)/50).exp()<1
    assert L*(92**2*A('.5').exp()+a*108**2+2*a*25*108)<A('7e4')
    assert L*((184+2*92**2)*A('.5').exp()+2*a*108)**2<A('4e9')
    assert L*92*A(2).sqrt()*(A('1.15')**2/2).exp()<1500
    assert 6*gamma(X)>A('1e-22') and (A(50)/25).exp()/(6*a)<36
    assert 90**2+a*94**2+2*a*9*94<10000
    e=A('.27')
    assert (225**2+2*45*225)*(e*e/2).exp()<80000
    assert 2*((225+45)*61000+225)*(e*e/2).exp()<A('4e7')
    assert G==52 and H==63 and H-45-1/A(G)>A('17.9')
    t=A('17.9')
    twosides=2/((2*A.pi()*G*e).exp()-1)+2*phi0*(-t*t/2).exp()/t
    dj=80000*twosides;df=A('4e7')*twosides
    h=A(10)/5**(2*q)
    p=1500*A('1e11')*n*h
    y=182*p+2*df
    z=2160*p+2*A(12).sqrt()*(6*A('1e11')*(A('7e4')+10000*5)*h+dj)
    D=n*A('4e9')*h
    assert A('1e-18').sqrt()+y+z+D.sqrt()<A('2e-9')
    out=[n*A('7e4')*h+2*dj,D+A('4e-9')*y,A('4e-9')*z]
    print('nodal price/force lattice, L2 projection, norm shifts F R, squares remainder, three totals',*[x.str(10) for x in [dj,df,p,y,z,D,*out]])
    return out
def main():
    B=A('.000247'); m=12
    rad=A(envelope(13))**2
    constants()
    DJ,DF,DR=real()
    delta=DJ+345*DF+A('31.25')*DR
    assert delta<A('1e-31')
    params=integration(13,38)
    out=[]
    for j in range(-1,m):
        b=B*(A.pi()*(2*j+1)/(4*m)).cos() if j>=0 else A(0)
        J,F,R0=sample(params,b)
        assert F<A('1e-18') and R0<A('1e-18')
        z=J-345*F-A('31.25')*R0
        print('sample',j,J.str(39),F.str(12),R0.str(12),z.str(39),flush=True)
        if j<0:base=z-delta
        else:out.append(z)
    coef=[sum(t*((2*j+1)*k*A.pi()/(2*m)).cos() for j,t in enumerate(out))*2/m for k in range(1,m)]
    D1=2*delta*m**3/3+4*A('1e13')*m**2/rad**m/(1-(1+1/A(m))**2/rad)
    slope=2*(coef[0]-sum(abs(t)*k*k for k,t in enumerate(coef[1:],2))-D1)/B**2
    print('interpolation',D1.str(12),'net lower',base.str(40),'slope',slope.str(24))
    assert base>A('.16692231009554064768247581') and slope>A('1.08458e-7')
    print('PASS continuous net lower')
if __name__=='__main__':main()
