"""Independent numerical tests for the retained geometry.
Run directly with Python 3.12 and python-flint 0.9.0. No imports from the certificate.
Inputs are the stated enclosures in retained/sections/geometry-details.tex
and retained/Localization.tex, not a rederivation of the physical error bounds.
"""
from flint import arb as A, acb as C, ctx
if not __debug__:
    raise RuntimeError("Use assertions")
ctx.prec=148
normalizer = 1/(2*A.pi()).sqrt()
def phi(z):
    return normalizer*(-z*z/2).exp()
def Q(x):
    return (A(x)/A(50).sqrt()).erfc()/2
def excess(x):
    return 5*phi(A(x)/5)/Q(x)-A(x)
def response(d,L):
    # Gaussian integrals directly in the noise, no Taylor linearization.
    def integrand(z,analytic):
        P=1/(1+(-L+d*d/2-d*z).exp())
        return phi(z)*P*(2*d**3*P*(1-P)-2*d + C(0,1)*d*d*P)
    # Meromorphic integrand, acb returns a nonfinite ball at poles.
    I=C.integral(integrand,-14,14)
    err=2*phi(A(14))/14*(2*d**3+2*d+d*d)
    assert err<A('1e-39')
    return I.real+A(0,err),I.imag+A(0,err)
# Sign,d,z,L,m,alpha,eta,rho,nu,B,required F-margin,required E-margin
rows=[
(-1,"8.054 4.1334 8.9795 .745 .999 .999 -.000042 -.00260 .01872776 300 300"),
(1, "8.094 4.1594 9.0715 .751 1.008 1.008 1e-11 .001439 .01827224 300 300"),
(-1,"8.0707 4.1424 9.0180 .7476 1.0023 1.0019 -.000018 -.00220 .01857008 10 10"),
(1, "8.0770 4.1504 9.0330 .7478 1.0048 1.0041 1e-11 .000979 .01842992 10 10"),
(-1,"8.70 4.465 12.3493 .6009 .9985 .9978 -.0000017 -.00061 .01988 50 137"),
(1, "8.72 4.48 12.408 .6015 1.009 1.0072 1e-11 .000009 .01650 91 52")]
for sign,line in rows:
    d,z,L,m,a,b,r,n,B,DF,DE=map(A,line.split())
    F,E=response(d,L)
    D=A('.08')*(d-z-m)-a*F-r
    K=A('.04')*d*(d-2*z)+b*E+n-B
    Fmargin=sign*D*10**6
    Emargin=-sign*K*10**6
    print("d =",d.str(8,radius=False)," | signed force and cost margins (1e-6):", Fmargin.str(13), Emargin.str(13))
    assert Fmargin>DF and Emargin>DE
    assert A('.08')*(d-z)>A('.8')*b*F
    if sign<0: assert A('.08')*(d-z)-6*b*F/7>A('.08')
# Direct Q and mean values for both final corners and the next endpoint.
for t in ['40.3597','40.385']:
    print("Gaussian mean excess",t,excess(t).str(13))
    assert (A('.6009')<excess(t) if t=='40.3597' else excess(t)<A('.6015'))
low=((Q("31.979")-Q("40.09"))/Q("40.3597")).log()
high=(Q("31.966")*(1+A('.0000014'))/Q("40.385")).log()
print("log odds at test bounds",low.str(13),high.str(13))
assert A("12.3493")<low and high<A("12.408")
r=Q("48.80")/(Q("40.386")-Q("48.80"))
print("ray / retained sixth mass", r.str(13))
assert r<A('2.56e-7')
debit=A('.08')*(A('.04')*Q('39.50')+4*A('1.1')*A('2.6')*Q('40.46'))
print("11-panel continuation debit",debit.str(13))
assert debit<A('.31e-15')
