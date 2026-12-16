"""Independent fixed-action test using the size-biased second moment of the binary overlap."""
import os
if not __debug__: raise RuntimeError('Enable assertions')
from flint import arb as A,ctx
ctx.prec=320
def a(x):return x if isinstance(x,A) else A(str(x))
pi=A.pi()
def Q(x):return (x/A(2).sqrt()).erfc()/2
def phi(x):return (-x*x/2).exp()/(2*pi).sqrt()
def q(x):return Q(x/5)
def g(x):return phi(x/5)/5
def show(*args):print(*[x.str(12) if isinstance(x,A) else x for x in args])
def trial(lo,hi,H,d,c,L):
 lo,hi,H,d,c,L=map(a,(lo,hi,H,d,c,L))
 b=H-a('.25')
 k=a('.04');z=(1+a('.95').sqrt())*H
 assert k*d>a('.002')*H and z>d and b>0
 def movement(m):
  # integrate D in h between b and H, H and z, and above z
  def part(v,w,s,t,r):
   wq=wd=ww=A(0)
   if w is not None:wq=q(m+w);wd=g(m+w);ww=(w-m)*wd
   I=q(m+v)-wq
   J=25*(g(m+v)-wd)-m*I
   K=(25+m*m)*I+25*((v-m)*g(m+v)-ww)
   return s*I+t*J+r*K
  return (part(b,H,-k*d*d,2*k*d,-a('.002'))+
          part(H,z,k*(z*z-d*d),2*k*(d-z),0)+
          part(z,None,-k*d*d,2*k*d,-k))/q(m+b)
 yL,yU=movement(lo),movement(hi)
 J=a('5.7');N=q(hi+b);w=a('.59');p=a('.08')
 t=J*L
 mass=q(hi-c)-q(hi)+(a('12.5')*t*t-hi*t).exp()*(q(hi-25*t)-q(hi+b-25*t))
 ell=(mass/N).log()
 y=d/2+(ell+(p/(1-p)).log())/d
 assert 0<y<J and p*d*d*y>2*d+w and L*b<w
 # square of a shifted hyperbolic secant random variable, scaled
 m1=(ell**2+pi**2)/(2*d*d)
 m2=(ell**4+6*ell**2*pi**2+5*pi**4)/(4*d**4)
 ratio=1-(m1*m1/m2)*(1-(-m2/m1).exp())
 binary=d*phi(d/2)*pi*(ell/2).exp()*ratio
 left=(2*w*d+w*w+p*d*d)*Q(d-y)
 right=d*d*(q(hi)/N-1)*Q(J-L*b)
 cut=a('4.6');G=d+4
 assert G-cut>2/G and N*(4*cut+8).exp()>1
 remote=G*G*Q(G-cut)/N+(4*cut+16)*phi(cut)+20*Q(cut)
 up=binary+left+right+remote
 show('row',lo,hi,H,d,c,L)
 show('log ratio, threshold, weighted branch bound, minimum suffix mass',ell,y,mass,N)
 show('movement at two ends',yL,yU)
 show('binary, left, right, remote, upper',binary,left,right,remote,up)
 show('gain',yL.min(yU)-up,'threshold slack',p*d*d*y-2*d-w)
 assert yL.min(yU)-up>a('.00424') and p*d*d*y-2*d-w>a('.85')
 assert (lo<a(10) or yL.min(yU)-up>a('.0142'))
rows=[('7.50','10.40','4','7.20','4.19','.100'),
      ('10.40','15.20','4.15','7.50','4.36','.135'),
      ('15.20','23.30','4.40','8.05','4.36','.135')]
for values in rows:trial(*values)
print("PASS")
