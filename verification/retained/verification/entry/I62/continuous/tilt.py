"""Signed local comparison for monotone Gaussian reports by linear interpolation."""
from os import environ
from flint import arb as R, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec = 144
def phi(z): return (-z*z/2).exp()/(2*R.pi()).sqrt()
def tail(z): return (z/R(2).sqrt()).erfc()/2
A=R(3)
p=phi(A)
q=tail(A)
assert R('3.36')**3 * phi(R('2.64')) < R('.5')

def side(sign,d,w):
    if d.is_zero():
        return p,A*p/2-w*q
    u=(tail(A-sign*d)-q)/d
    return sign*u,(u-sign*p)/d-w*q

def bands():
    indices=[11*i for i in range(9)]+[100,108,116,120]
    for a,b,c in zip(indices[:-1],indices[1:],[10]*8+[45,85,97,99],strict=True):
        for i,j in ((a,b),(-b,-a)):
            l,r=R(i)/40,R(j)/40
            m=tail(l)-tail(r)
            right=(phi(l)-phi(r)-l*m)/(r-l)
            assert 0<right and right<m
            yield l,r,R(c)/100,(m-right,right)

def check(w,a,b,k,required):
    a,b=R(a)/100,R(b)/100
    # Unmasked tail positivity at d=b on y=-3 and d=0 on y=+3.
    assert (-(A+b/2)*b).exp()+b*A-1-w*b*b>0 and w<4
    target=(lambda d:R('.0205')+R('2.3')*d*d) if w==3 else (lambda d:R('.77')*d-R('.072'))
    cells=list(bands())
    assert len(cells)==24
    slack=low=R(1)
    h=(b-a)/k
    for j in range(k):
        s,t=a+j*h,a+(j+1)*h
        out=[R(0),R(0)]
        for sign in (-1,1):
            for i,d in enumerate((s,t)):
                x,y=side(sign,d,w)
                assert x>0 and y>h*h/192
                out[i]+=x*x/(y-h*h/192)
        for l,r,c,m in cells:
            high=(s*r).max(t*r).exp()
            curvature=R(1).max(((l-t)*(l-t)).max((r-s)*(r-s))-1)
            eps=high*(h*h*curvature+(r-l)**2*t*t)/8
            for i,d in enumerate((s,t)):
                for v,mu in zip((l,r),m):
                    value=(d*(v-d/2)).exp()
                    lower=value-v*d-c*(1+w*d*d)-eps
                    assert lower>R('.0089')
                    low=low.min(lower)
                    out[i]+=mu*(abs(value-1)+eps)**2/lower
        for d,u in zip((s,t),out):
            slack=slack.min(target(d)-u-(R('2.3')*h*h/4 if w==3 else 0))
    assert slack>R(required)
    print('delta',w,'spacing cells',k,'noise cells',len(cells),'min core Y',low.str(10),
          'margin',slack.str(12),'>',required)

if __name__=='__main__':
    check(3,0,25,8,'.0014')
    check(2,25,36,4,'.0128')
    print('PASS tilted estimates, 288 bilinear rectangles and both complete tails at',ctx.prec,'bits')
