"""Scalar comparisons linking the measured hypotheses. Supersedes no physical occupation test."""
import os
from fractions import Fraction as Exact
from flint import arb as R,ctx
assert __debug__ and "WITS_SHARED_SLOT_FD" in os.environ
ctx.prec=384
def a(z):return R(str(z))
def row(t):return tuple(map(a,t.split()))
def q(z):return (z/R(50).sqrt()).erfc()/2
def g(z):return (-z*z/50).exp()/(R(50)*R.pi()).sqrt()
def m(z):return 25*g(z)/q(z)-z
def show(text,*z):print(text,*[x.str(14) for x in z])
# Before the fifth signs.
v=a('.03866')*a('.80')
assert 25/a('31.94')<a('.80')
assert v**2<a('.000981') and 3*v**3<a('.000094') and 9*v**4<a('.000009')
assert a('.0313')**3/4<a('8e-6')
assert 25-a('31.95')*m(a('31.95'))-m(a('31.95'))**2<a('.542')
assert a('.08')*(a('4.40')+25/a('38.81'))+a('.17')/a('3.75')<a('.45')
# Repeating the two moment rows after H69, H70 and H72.
R0,R1=row('40.09 40.76')
T0,T1=row('31.966 31.979')
assert a('35.894')+a('4.20')>R0 and a('35.906')+a('4.85')<R1
for L,X,u,v,b,c,rad,k in [
 row('.03865 31.966 .0313 .000981 .000094 .000009 .34 8'),
 row('.03854 40.09  .0241 .000581 .000045 .0000031 .367 4')]:
 z=L*25/X
 show("post-occupation bounds",z,z*z,3*z**3,9*z**4,u**3/4)
 assert z<u and z*z<v and 3*z**3<b and 9*z**4<c and u**3/4<k/10**6
 assert L*(R1-T0 if k==8 else a('9.50'))<rad
# Shifted test at .24, from precise signed pass and continuation.
assert a('8.070')-a('.24')>a('7.80')
assert a('8.070')+a('7.51')-a('.23')>a('15.10')
assert a('8.10')-a('.00002275')>a('8.09')
assert a('8.079')+a('.00002275')<a('8.079023')
assert q(R0)/(q(T1)-q(R0))<a('.000009')
assert q(T1)-q(R0)>a('6.5e-11')
assert a('9.02546627')-a('.010')-a('.000035')>a('9.0149')
assert a('9.02546627')+a('.010')<a('9.0360')
# Independent joins to H73 and J76. At the earlier contact, n-v bound prevents truncation at 39.50.
assert a('35.894')+a('.037')+a('3.75')>a('39.50')
assert a('35.906')+a('9.44')+a('4.40')<a('49.75')
assert Exact('43.98')+Exact('4.15')==Exact('48.13')
assert a('8.665')>a('8.07') and a('8.75')<a('9.5')
assert m(R0)<a('.61')
w0,w1=row('44.5947 44.625023')
r0,r1=row('40.359 40.386')
nmin=w0-a('.0241')+a('.0176')*(w0-a('.0241')-r1)
assert nmin+a('4.15')>a('48.79424')
Q=a('40.371663110923566402207624554933947971777705')
assert Q-r0<a('.0155') and r1-Q<a('.0155')
assert a('35.894')-a('.0313')>a('36.05')-a('.21') and a('35.906023')+a('.34')<a('36.05')+a('.21')
assert w0-a('.0241')>a('44.76')-a('.21')
assert w1+a('.03854')*(a('48.78')-r0)<a('44.94957')
show('sixth coverage',nmin+a('4.15'),w0-a('.0241'),w1+a('.03854')*(a('48.78')-r0))
print("PASS for scalar joins at the given occupations, estimates and slopes.")
