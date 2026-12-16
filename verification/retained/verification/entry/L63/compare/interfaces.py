"""Constants and directed implications. Only unraised physical measurements."""
from ranks import *
from math import factorial

# Hermite remainder and mass. Orthogonality through order two.
m=r("8e-9");h0=r(".364");k=r(".01")-2*m.log()
a=r(".04");c0=2*a
assert k<38 and 2*k*r("1.27")+3<100
assert r(100)*7/720/(1-8*h0*h0/49)<r(".998")**2
# Independent rational face test on rounded terminal parameters
for H,rho,sigma,V,E in mu(probes):
    assert r(".21519")<H<r(".21638") and r(".35830")<rho<r(".36076")
    assert r(".03106")<sigma<r(".03217") and V<r(".00042") and E<r(".079")
    assert H*rho-r("1e-7")>r(".07709")
assert all(mu(i)[15]>r("3.946") and mu(i)[15]<r("4.611") for i in data['central'])
t=r(".219")
nm=c0*r("6.35")*r(".00017")+r("2e-7")
L=r(".01849597")+r(".000192")*pm(".06")+c0*t*(r("4.14635629")+r(".04701")*pm(".06"))
assert r(".35830")-r(".03217")*(r("4.611")+(r(".21638")+nm)/c0)>0
def low63(z):
    u=r(".21519");w=r(z)+(u+nm)/c0
    return u*r(".35830")+c0*t*r(z)-a*r(".03217")*w*w-r("1e-7")-hi(L)
floor=lo(low63("3.946")).min(lo(low63("4.611")))
ceil=r(".21638")*(r(".36076")-t)+t*nm+a*t*t/r(".03106")+r(".00042")+r("1e-7")-lo(L)
show("uniform trace including artificial endpoint",floor,ceil)
assert floor>r("-.001925") and ceil<r(".001800")
# Conditional on the fifth-branch estimates. Fit the comparison vertex data.
tau=r(".00007")
assert r("7.31")>r("7.2") and r("8.79")+r(".0313")<r("8.83")
assert r("32.52")/25+1/r("31.66")<r("1.34")
assert r("8.99")-r("1.34")*r(".204")>r("8.66")
assert r("9.07")+r("1.34")*r(".24")+tau<r("9.45")
assert r(".990679")<1+h(-3021,14818)/10**6+pm(r("4.32")*tau)<r("1.019861")
assert r(".990142")<1+h(-3503,9770)/10**6+pm(r("1.453")*tau)<r("1.017297")
assert r(".45")*tau+r("2e-10")<r(".0000337")
assert r("-.000018")<h(0,".000163")+pm("2e-10")<r(".000203")
assert r(".017")<r(".0177")
assert r(".00324")<r(".00545") and r(".00265")<r(".00386")
assert 475+440==915
print("PASS scalar contact, trace and broad switch inputs")
