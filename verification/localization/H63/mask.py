"""Standalone directed numerical checks for mask.md. Python 3.12 + python-flint 0.9.0."""
from flint import arb as A,ctx,fmpq,fmpq_poly
from math import comb,factorial
if not __debug__: raise RuntimeError('Run without -O')
ctx.prec=220
def Q(x):return (x/A(2).sqrt()).erfc()/2
def phi(x):return (-x*x/2).exp()/(2*A.pi()).sqrt()
def residual(d,k):return A('.0205')+A('2.3')*d*d if k==3 else A('.77')*d-A('.072')
a=A(3)
tips=[(A('.275')*i,A('.275')*(i+1),A('.10')) for i in range(8)]
tips.extend(tuple(map(A,s.split())) for s in ['2.2 2.5 .45','2.5 2.7 .85','2.7 2.9 .97','2.9 3 .99'])
for k,step,z in [(3,A('.03125'),A(0)),(2,A('.0275'),A('.25'))]:
  gaps=[]
  ym=[]
  tm=[]
  end=z+(8 if k==3 else 4)*step
  assert (-3*end-end**2/2).exp()+3*end-1-k*end**2>0
  for i in range(8 if k==3 else 4):
    s=z+i*step
    t=s+step
    for d in [s,t]:
      g=residual(d,k)-(A('2.3')*step**2/4 if k==3 else 0)
      for sign in [1,-1]:
        for u,v,rho in tips:
          l,r=(u,v) if sign==1 else (-v,-u)
          h=(phi(l)-phi(r)-l*(Q(l)-Q(r)))/(r-l)
          eps=max((s*r).upper(),(t*r).upper()).exp()/8*(step**2*max(A(1),((l-t)**2-1).upper(),((r-s)**2-1).upper())+(r-l)**2*t**2)
          for y,p in [(l,Q(l)-Q(r)-h),(r,h)]:
            D=(d*y-d*d/2).exp()
            Y=D-d*y-rho*(1+k*d*d)
            assert Y-eps>A('.0089')
            ym.append((Y-eps).lower())
            g-=p*(abs(D-1)+eps)**2/(Y-eps)
        if d==0:
          x=phi(a)
          y=a*phi(a)/2-k*Q(a)
        else:
          N=Q(a-sign*d)-Q(a)
          x=sign*N/d
          y=(N-sign*d*phi(a))/(d*d)-k*Q(a)
        assert y-step**2/192>0
        tm.append((y-step**2/192).lower())
        g-=x*x/(y-step**2/192)
      gaps.append(g.lower())
  assert min(gaps)>A('.00142731' if k==3 else '.01287382')
  print('Tilt delta, minimum finite and tail denominators, minimum margin',k, *(min(row).str(16) for row in [ym,tm,gaps]))
for x in [A(0),A('.12')]:
  u=A('.205')
  V=A('5.05')-A('3.5')*x
  D=lambda d:x+A('.08')*V*(d-u)+(A('1.0195')+3*x)*u**2-A('2.3')*u**4-A('.04')*d*d
  B=lambda d:x+d*d*(A('1.072')+2*x-A('.77')*d)
  w,v=A('.25'),A('.36')
  M=B(v)
  nums=[x+A('.04')*(V-A('1.4'))**2-A('.00183')*V**2,B(w)-D(w),2*w*(A('1.072')+2*x)-3*A('.77')*w*w-A('.08')*(V-w),M-D(v),M+A('.168')*(A('.31')-M)-D(v)-A('.008')*(V-v)]
  assert all(t>A(r) for t,r in zip(nums,['.48623','.00050629','.00762','.00320','.00320']))
  print('A mark, boundary price, initial margin and derivative, final margins',x.str(4), *(r.str(12) for r in nums))

ctx.prec=170
def band(a,b,d,u):
 h=A(1)/400
 sites=sum(1/((y*y/2).exp()/u+((y-d)**2/2).exp()) for i in range(4*a,4*b) for y in [h*(i+A('.5'))])
 return sites*d*d/(2*A.pi()).sqrt()*h*(1-(1+d*d/4)*h*h/24)
aa=['1.5','2','97/30','3.6','4','4.3','4.75','5','6']
bs=['.6966','.8991','.8225','.6971','.5487','.4417','.3013','.2368','.0747']
edges=[-600,-300,-290,-270,-250,-220,220,250,270,290,300,1000]
ws=[100,99,97,85,45,10,45,85,97,99,100]
for r,lo in zip(aa,bs):
 d=A(r)
 z=band(-600,1000,d,1)
 assert z>A(lo)
 print('Equal weights',r,z.str(12))
l,h,s=A('3.8'),A('4.8'),A('4.55')
b=m=A(0)
for i,w in enumerate(ws):
 vals=[band(edges[i],edges[i+1],d,7*A(w)/100) for d in [l,h]]
 p=vals[0]
 q=(vals[1]/p).log()
 t=p*((s-l)*q).exp()
 b+=t*(1+q*(h-s));m+=q*t
assert b>A('.66718') and m<A('-.25688')
print('Masked tangent and slope',b.str(12),m.str(12))
ctx.prec=200
for i in range(2,8):
 a,b,y,z=map(A,[aa[i],aa[i+1],bs[i],bs[i+1]])
 m=(z/y).log()/(b-a)
 r=a+(-A('.36')/m/y).log()/m
 r=a.max(b.min(r))
 excess=y*((r-a)*m).exp()-A('1.984')+A('.36')*r
 assert excess>A('.00213')
 print('Equal weight chord minimizer and excess',r.str(9),excess.str(10))
kn=[11,13,15,17,20,22,24,26,27,28,29,30,31,32,34]
alphas=[3624,3580,3528,3466,3347,3200,3050,2770,2460,2200,1980,1780,1070,1070,1070]
x=fmpq_poly([0,1]);v=x*x
def f(y):return fmpq(str(y))
z=[]
for lo,hi,lam,c,k in [(11,17,4,1240,'1/4'),(17,22,'7/2',1149,'1/4'),(22,28,3,1031,'1/16'),(28,34,3,1031,0)]:
 l=f(lam); C=f(c)/1000;k=f(k);r=A(l-1).sqrt()
 val=4*r*Q(r)/phi(r)-2
 assert val>A(C)
 print('Forcing',lam,val.str(14))
 for i,w in zip(kn,alphas):
  if not lo<=i<=hi:continue
  p=f(i)/100;p0=min(f(31)/100,p);a=f(w)/100000
  d=1+k*v*v;e=d-25*a
  M=f(48)/100
  T=sum((-1)**(j+1)*(l*v)**j/factorial(2*j) for j in range(1,5))
  res=d*e*(p-p0+(C/l-p)*T-v/2000)-(M-p0)*(d-1)*e-a*v*d
  if res[0]==0:
   assert res[1]==0
   res=res.right_shift(2)
  assert res.degree()<=16
  small=f(1)
  for j in range(16):
   q=res(x*3/32+f(3*j)/32)
   val=min(sum(q[m]*comb(i,m)/f(comb(16,m)) for m in range(i+1)) for i in range(17))
   small=min(val,small)
  D=d(f(3)/2); H=a/(D-25*a)+f(1)/2000
  z.append([small,f(696)/1000-p-M+(M-p0)/D-f(9)/4*H,f(696)/2500-4*H,p0+a*f(49)/4-f(42)/100,p0+16*a-M])
mins=[A(min(col)) for col in zip(*z)]
assert all(v>A(l) for v,l in zip(mins,['.00012793','.01200','.02853','0','0']))
print('C Bernstein minimum, last distance margins, price floor margins',*(v.str(10) for v in mins))
print('PASS local mask, tilt and auxiliary numerical inputs')
