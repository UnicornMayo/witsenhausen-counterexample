"""Independent order comparison at the three interfaces of groups 4,5,6.
Run via supervisor. rank.py covers the last of these interfaces.
"""
from rank import *

# Shared inequalities from log-concavity of the binary price and a crude
# second moment <=16 in the logit integral, avoiding high hyperbolic moments.
for d,l in (row('7.2 10'),row('8.07 13.20')):
    assert d/4-1/d-(l*l+16)/d**3>R('1.34')
    assert R('.25')+1/d**2+3*(l*l+16)/d**4<R('.41')
    assert 1/d**2<R('.02') and R('.5')-l/d**2>R('.29')
assert sqrt(R('.41')*R('.02'))<R('.091')
assert R('1.34')-R('.41')/R('1.34')>R('1.03')
assert R('.091')/R('1.34')<R('.07') and R('.27')/R('1.34')<R('.203')
assert R('.57')*R('1.66')<R('1.03') and R('.57')+R('1.66')*R('.203')<1
assert R('1.0081')*R('.203')*R('.39')*R('1.66')+R('.028')<twoa*R('4.18')
print("PASS joint binary derivative bounds")
# All inequality domains and constants are decimals. Preserve the shared
# signed phase. Hold the two physical additive errors fixed at a solution.
Q0,Q1,Z0,Z1,D0,D1,L0,L1,P0,P1,t0=row('31.97209689073855 1.237178024180 4.14635629 .04701 8.07401227 .09158 9.02546627 .46110 .01849597 .000192 .01752')
lo,hi=row('31.66 32.52')
assert gamma(lo)/q(lo)>R('1.28') and gamma(hi)/q(hi)<R('1.34')
assert m0(hi)>R('.72') and m0(lo)<R('.77')
assert q('38.81')/(q('32.14')-q('38.81'))<R('.000070')
assert twoa*(R('4.40')+25/R('38.81'))+R('.17')/R('3.75')<R('.45')
def sym(t):
    v=R(t)
    return hull(-v,v)
def constants(narrow):
    if narrow:
        Y=hull('-.00129','.00173')
        B=hull('-.00191','.00117')
        J=hull('-.00073','.00089')
        af,ae=hull(2532,4852),hull(1984,3817)
        tau=R('.000015')
    else:
        Y,B,J=map(sym,('.00265','.00324','.00195'))
        af,ae=hull(-3021,14818),hull(-3503,9770)
        tau=R('.000070')
    alpha=1+af/10**6+sym(R('4.32')*tau)
    eta=1+ae/10**6+sym(R('1.453')*tau)
    U=B+hull(0,tau)
    ep=R('2e-10')
    rho=sym(ep+R('.45')*tau)+hull(-twoa*R('9.15')*tau,0)
    e=hull(-ep,R('.000163')+ep)
    delta=e-hull(0,a*R('.03866')*R('.77')**2)-J
    assert R('.9966')<alpha<R('1.0152') and R('.9963')<eta<R('1.0099')
    assert twoa*R('.72')+rho>0 and alpha>R('.8')*eta
    return Y,U,alpha,eta,rho,e,delta

# Full comparison domains. At an actual solution or one of the tested
# points with s=z-Z and d>=7.2 the diagonal argument holds with ell in (0,10).
def anchors(b,narrow):
    return (Q0+Q1*b+(R(0) if narrow else sym('1e-12')),Z0+Z1*b,D0+D1*b,L0+L1*b,P0+P1*b)
for narrow in [False,True]:
    Y,U,alpha,eta,rho,e,delta=constants(narrow)
    b=R(0) if narrow else sym('.060')
    Qc,Zc,Dc,Lc,Pc=anchors(b,narrow)
    assert lo<Qc<hi
    assert 0<Lc+U+R('1.34')*(lo-Qc) and Lc+U+R('1.34')*(hi-Qc)<10
    assert Zc+lo-Qc-Y>R('3.7')
    assert twoa*R('3.7')>t0
lam=hull('1.28','1.34')
def mean(t):return hull(m0(t.high()),m0(t.low()))
def check(sign,s,y,narrow):
    Y,U,alpha,eta,rho,e,delta=constants(narrow)
    N=1 if narrow else 32
    hs=[]
    gs=[]
    for j in range(N):
        b=R(0) if narrow else (hull(j,j+1)*2/N-1)*R('.060')
        Qc,Zc,Dc,Lc,Pc=anchors(b,narrow)
        d,z,T=Dc+y,Zc+s,Qc+Y+s
        ell=Lc+U+lam*(Y+s)
        assert 8<d and z<R('4.2') and lo<T<hi and 0<ell<10
        adverse=lambda v:v.low() if sign<0 else v.high()
        F,E=binary(d.high() if sign<0 else d.low(),adverse(ell))
        assert F>0 and E>0
        # F and E decrease in d, increase in the log mass. No policy
        # corresponding to any of the adverse corners is needed.
        H=twoa*(d-z-mean(T))-adverse(alpha)*F-adverse(rho)
        G=a*d*(d-2*z)+adverse(eta)*E-Pc+t0*s+adverse(delta)
        if sign<0:
            Fmax,_=binary(d.low(),ell.high())
            assert Fmax<R('.28') and twoa*(d-z)-R('.8')*eta*Fmax>0
        hs.append(sign*H)
        gs.append(-sign*G)
    target={(False,-1):(822,335),(False,1):(946,383),(True,-1):(369,641),(True,1):(363,237)}
    hf,gf=target[(narrow,sign)]
    assert all(v>R(hf)/10**6 for v in hs)
    assert all(v>R(gf)/10**6 for v in gs)
    print("PASS", "refined" if narrow else "wide",sign,"tests",N,
          "force/price lower in millionths",min(v.l for v in hs)//10**(places-6),min(v.l for v in gs)//10**(places-6))
check(-1,R('-.009'),R('-.011'),False)
check( 1,R('.011'),R('.0143'),False)

# At the ten-cut root, use the original signed comparisons to enter the
# compact physical reconstruction at zero anchors. There is no phase switch here.
beta=R('.000119')
s0=hull('-.00901','.01101')
y0=hull('-.01102','.01432')
assert R('-.009')-beta*Z1>s0.low() and R('.011')+beta*Z1<s0.high()
assert R('-.011')-beta*D1>y0.low() and R('.0143')+beta*D1<y0.high()
Y,U,alpha,eta,rho,e,delta=constants(True)
T=Q0+Y+s0
w=Q0-Z0+Y+D0+y0
Rmin=w.low()-R('.0313')+R('3.75')
rmax=q(Rmin)/(q(T.high())-q(Rmin))
assert rmax<R('.000015')
assert R('4.135')<Z0+s0<R('4.158')
assert R('8.059')<D0+y0<R('8.089')
assert R('9.003')<L0+U+lam*(Y+s0)<R('9.048')
print("PASS preliminary log and tail, tail ratio upper in 1e-10 units", -(-rmax.h//10**(places-10)))
check(-1,R('-.0045'),R('-.004'),True)
check( 1,R('.0045'),R('.004'),True)
s=sym('.0045')
T=Q0+Y+s
d=D0+sym('.004')
v=Q0-Z0+Y+d
dl=U+lam*(Y+s)
assert R('31.966')<T<R('31.979') and R('35.894')<v<R('35.906')
assert R('8.070')<d<R('8.079') and abs(dl)<R('.010')
assert abs(Y+s)+Q1*R('.00012')+R('1e-12')<R('.00737')
_,Emin=binary(d.high(),L0+dl.low())
_,Emax=binary(d.low(),L0+dl.high())
assert R('.088')<eta*hull(Emin,Emax)+e<R('.092')
print("PASS direct fifth measurement without linearized binary functions")


# Final handoff in coordinates (w,R), without implicit root finding or
# derivatives of roots. Only signs at two corners are needed. The following
# tests the horizontal price derivative at the entire lower test segment.
rminus,wminus,rplus,wplus=row('40.359 44.5947 40.386 44.625023')
um,up=row('35.894 35.906023')
assert wminus-um>=R('8.7007') and wminus-um<=R('8.7007')
assert wplus-up>=R('8.7190') and wplus-up<=R('8.7190')
assert wminus-up>R('8.07')
assert R('40.09')-up>R('4.18') and R('40.76')-um<R('4.87')
Lmax=log(q('31.966'))+R('1.4e-6')-log(q(rminus))
Fmax,_=binary(wminus-up,Lmax)
assert twoa*(wminus-rminus)-R('.78')*R('1.0081')*Fmax>R('.03')
assert R('.99849')>R('.78')*R('1.0081') and twoa*R('.596')>R('1e-6')
assert -twoa*R('4.18')+R('.028')<0
print("PASS direct horizontal price lower at the adverse lower sixth test")
