"""Physical interface checks and one common price for the completed panel."""
from ranks import *
import re
def price(t):
    return r('1.08e-7')*t*t/(1+r('.08')*t*t+r('.009')*t**4)-r('2.19e-10')-r('1.2e-10')*t.min(I)**2
def nine_price():
    # Direct squared energies from finish.py. No pointwise residual is used.
    debit=302*r('6.1e-7')**2+25*r('3.8e-7')**2
    assert debit<r('1.2e-10')
    assert r('1.08e-7')*r('.991')/r('1.089')**2>r('1.2e-10')
    p=price(r('.055')); b=price(r('.914'))
    assert r('1.072e-10')<p<b<price(I) and b<price(r('3.38'))
    show('force and rank cost, full and short margin before completion',debit,p,b)
def complete():
    D,H,h,x0,z,a0,b0,l,L,low,high=map(r,['7.70','4.004','3.883','3.876','7.33','.05','.26','6.638','7.617','25.232','28.004'])
    w=H-r('3.681');ratio=tail(high-w)/tail(high)-1
    assert 0<ratio<r('.449') and tail(high)-tail(high+6)>r('8e-9')
    assert b0*(-l).exp()<r('.001')
    # A chord on the support, no variance of the last population required.
    v=a0*b0+(b0-a0)*r('.001')
    assert l-v/2>r('6.62')
    # Physical fixed point lies in u+[-.05,.26] and has price <= .17.
    # No test on the mean action or terminal variance is needed here.
    assert (H+a0)**2+r('.17')/a<H**2+r('.21')/a
    # Separate upstream stationarity check for the initial measurement price.
    assert r('.17')+a*r('.04060')*r('4.61')**2<r('.205')
    strip=a*(H+(H**2+r('.21')/a).sqrt())*w*ratio
    assert (x0-b0)**2/(1+2*a)>(z-x0)**2
    t=r('6.801')
    y=t/2-r('6.62')/t
    dy=I/2+r('6.62')/t**2
    assert phi(y)*dy>r('.013') and t-r('.001')+y/((1+y*y)*dy)>z
    s=r('3.60')
    assert (s+r('.001'))**2<2*r('6.62')
    assert r('.013')*(s-b0)**2>a*(z+s-2*x0) and r('.026')*(s-b0)>a
    mean=25*density(high)/tail(high)-high
    net=a*((D-z)*(D+z-2*h-2*mean)+2*(25/low)**2*(-(z-H)*low/25).exp())
    assert net>0
    # Two earlier blocks using only the common .21 radius and center-gap domain.
    assert 2*r('6.54')-r('.42')>r('12.65') and 2*r('8.16')+r('.42')<17
    assert 3*r('6.54')-r('.42')>19 and 8*r('8.16')+r('.42')<66
    earlier=17**2*(Q(r('4.85'))+Q(r('7.80'))/r('8e-9'))+66**2*(Q(R(7))+Q(R(12))/r('8e-9'))
    j=D/2-L/D;k=D-j
    band=r('.20')
    def F(t):return (3*Q(t+band)+Q(t-band))/4
    assert k-b0>band
    p=(a0+r('.001'))/(a0+b0)
    terminal=(D+a0)**2*(F(j)+L.exp()*((1-p)*F(k+a0)+p*F(k-b0)))
    cost=strip+net+earlier+terminal
    margin=price(r('.914'))-tail(low)*cost
    show('strip, movement, earlier, terminal, total per tail mass',strip,net,earlier,terminal,cost)
    show('short panel net margin',margin)
    assert margin>r('8.19e-9')
def eleven_price():
    # Outward phase. Use the physical geometry with a single fixed center per label.
    B=pm(r('.060')); d=r('.0227')
    # cross59 uses c_i(0) + theta, not c_i(0) + V_i0 theta.
    assert all(r('.160')+r('.060')*abs(z[0]-1)<r('.172') for z in V[:5])
    x=right[4](B); t=right[4](B)+pm(d)
    center=coeff(10)[0]
    old=right[4]+P([-r('4.14635629')+r('8.07401227'),-r('.04701')+r('.09158')])
    offset=(old-center)(B)+pm(r('.00265')+r('.0195'))
    assert r('-.14')<offset<r('-.070') and t>r('31.86')
    assert r('.03866')*25/lo(t)<r('.0313')
    assert old(B)-r('.00265')-r('.0195')-r('.0313')+r('3.75')>r('39.50')
    assert (r('39.50')-r('31.86'))*r('.03866')<r('.296')
    assert r('.14')+r('.045')+r('.020')<r('.21') and r('.296')-r('.070')-r('.020')<r('.21')
    w=right[5](B)
    measure=d*(hi(t)*d/25).exp()*(hi(x)/25+1/lo(x))/(1-tail(lo(w))/tail(hi(x)))
    assert measure<r('.032')
    m=r('39.50')
    def Aperiod(x):return 25*density(x)-m*tail(x)
    def debit(x):return 4*a*Aperiod(m)*(Aperiod(m)-Aperiod(x))/tail(x)
    assert lo(w)>m and r(data[5]['speed'])>0
    charge=debit(right[5](Z))+debit(right[5](r('.060')))
    assert charge<r('3.303e-16')
    assert r('.16692231009554017380')-r('3.303e-16')>r('.1669223100955398')
    show('fifth mean offset, mass, fixed endpoint debit',offset,measure,charge)
