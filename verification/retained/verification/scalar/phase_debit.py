"""Checks for Sections 2 and 3 of Scalar, called by the common trial calculation.

check_price uses the eight tuples already enclosed in phase.certify(13).
No price samples or interpolation errors need a second quadrature.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
if __name__ == '__main__':
    raise SystemExit('Use the shared trial calculation in checks/run.py --value.')


def check_price(p, vals):
    """Use the error bounds in Appendix F.3 for each part of the price."""
    A = p.A
    B, rho, m, d, q = p.table[13]
    assert (B, rho, m, d, q) == ('.000247', '500', 8, '1e-30', 50)
    assert len(vals) == m
    L = A('.16692231009554064768247581')
    net = [H-L for j,f,r,H in vals]
    debit = [345*f+A('31.25')*r for j,f,r,H in vals]
    for name, data, lo, hi, norm in [
        ('corrected', net, '4.66681e-27', '4.66682e-27', '3.308520e-15'),
        ('debit', debit, '8.10650e-28', '8.10651e-28', '1.054289e-18')]:
        c = p.coefficients(data)
        intercept = p.value(c, A(-1))
        bound = sum(k*k*abs(ck) for k,ck in enumerate(c))
        assert A(lo) < intercept < A(hi) and bound < A(norm)
        if name == 'corrected':
            error, curvature = p.price_gap(c, A(rho)**2, A(d))
            assert error < A('9.465e-29') and curvature > A('1.92e-20')
            assert (sum(c)-intercept)/A(B)**2 > A('1.08459e-7')
        print('Scalar', name, 'intercept', intercept.str(13), 'derivative bound', bound.str(13))
    check_constants()


def check_constants():
    """Rational consequences of the sample bounds and the two differences."""
    B, E = Q('.000247'), Q('9.465e-29')
    H, D = Q('3.308520e-15'), Q('1.054289e-18')
    assert 2*(H+D)/B**2 < Q('1.085e-7')
    assert 2*D/B**2 < Q('3.457e-11')
    assert Q('4.66682e-27')+Q('8.10651e-28')+E < Q('5.573e-27')
    assert Q('4.66681e-27')-E > Q('4.57e-27')
    assert Q('8.10651e-28')+E < Q('9.054e-28')
    assert 80*Q('.04')*(Q('8.8')+2*Q('.15')) < Q('31.25')
    assert Q('9.054e-28') < 80*Q('3.37e-15')**2
    assert Q('3.457e-11') < 80*Q('6.58e-7')**2
    b = Q('4e-8')
    assert Q('3.37e-15')+Q('6.58e-7')*b < Q('3e-14')
    r = Q('.004')
    assert Q('5.1')*r*(Q('.162')+Q('1.39')) < Q('.033')
    assert 2*Q('.033')/r**2+2*Q('3.5')*2+4 < 4200

    def remainder(h, k, order, M):
        assert b+k*h <= Q('1.04e-6') < B
        return M*(k*k+k**4)*h**4/((k*k-1)*r**(order+4)*(1-(k*h/r)**2))+Q('1e-42')

    def gradient(h):
        return Q('1.001')*(Q('3.37e-15')/h+Q('6.58e-7'))

    h = Q('1e-7')
    mixed = (100*gradient(h)+gradient(10*h))/99+remainder(h, 10, 1, 160000)
    assert mixed < Q('7.08e-7')
    assert (mixed+7*Q('3e-14'))/2 < Q('3.55e-7')

    def cost(h):
        return Q('4.1e-11')+(Q('1.003e-27')+2*Q('4.1e-11')*b*b)/h**2

    h = Q('4e-8')
    error = (4*cost(h)+cost(2*h))/3+remainder(h, 2, 2, 30000)
    assert error < Q('3.2e-10')
    assert Q('1.08459e-7')-error-2100*Q('3e-14') > Q('1.08e-7')
    print('PASS scalar prices and tangent bounds from the same eight samples')


def check_membership(p, A):
    from flint import ctx
    with ctx.workprec(640):
        _membership(p, A)


def _membership(p, A):
    from flint import arb_poly as P
    import matrix67 as mat,model67 as model
    cuts,profiles=p.families[13]
    X=[P(x) for x in cuts]
    C=[list(map(P,row)) for row in profiles]
    assert all(x.degree()<=1 for x in X+sum(C,[]))
    orig=model.full()[1][3:16]
    centers=[A(row[0][0]) for row in orig]
    B=mat.err(A('4e-8'))
    Q=[x(B) for x in X]
    H=mat.err(A('.0001'))
    wide=[x(H) for x in X]
    assert all(abs(x[1])<2 for x in X)
    assert all(1<x[1] for x in X[2:12])
    assert all(A('6.54')<r-l<A('8.8') for l,r in zip(centers,centers[1:]))
    # Enclose all feasible cuts including the trial. The interval radius is
    # rounded outward. Use strict inequalities for trial membership.
    box=list(Q)
    for j in range(1,13):
        if j in (1,12):
            assert A('40.359')<abs(Q[j])<A('40.386')
            box[j]=(-1 if j==1 else 1)*mat.span(A('40.359'),A('40.386'))
        else:
            assert abs(Q[j]-X[j][0])<A('.00005')
            box[j]=X[j][0]+mat.err(A('.00005'))
        assert abs(box[j]-wide[j])<A('.016')
        if 5<=j<=8:
            assert X[j](-A('.0001'))<box[j]<X[j](A('.0001'))
    gsum=sum(mat.hi(mat.g(x)) for x in box[1:-1])
    assert gsum<A('.16')
    slopes=sum(mat.g(Q[j])*X[j][1] for j in range(5,9))
    jumps=[sum((-1)**k*v(B) for k,v in enumerate(C[j]))-sum(v(B) for v in C[j-1]) for j in range(5,9)]
    print('centered four slope',slopes.str(12),'min jump',min(map(mat.lo,jumps)).str(12),'product',(slopes*min(map(mat.lo,jumps))).str(12))
    assert A('.15237')<slopes<A('.15238') and all(x>A('6.334') for x in jumps)
    assert A('.15237')*A('6.334')>A('.965')
    slope=sum(mat.g(wide[j])*X[j][1] for j in range(5,9))
    assert A('.15237')<slope<A('.15238')
    assert all(abs(x)<31 for x in box[5:9])
    assert sum(mat.g(Q[j]) for j in range(1,13))<A('.16')
    assert all(0<=x[1]<A('1.35') for x in X)
    for j in range(1,13):
        window=box[j] if j in (1,12) else X[j][0]+mat.err(A('.001'))
        assert abs(box[j])<41 and abs(box[j]-Q[j])<A('.016')
        assert mat.g(window)/mat.g(Q[j])<A('1.032')
        assert mat.g(Q[j])/mat.g(box[j])<A('1.032')
        assert mat.g(Q[j])*X[j][1]/mat.g(box[j])<A('1.40')
    floor=A(1)
    for i,(l,r,row) in enumerate(zip(box,box[1:],C)):
        # Direct mass enclosures allow both endpoint vectors to vary.
        mass=mat.span(mat.mass(mat.hi(l),mat.lo(r)),mat.mass(mat.lo(l),mat.hi(r)))
        trial=mat.span(mat.mass(mat.hi(wide[i]),mat.lo(wide[i+1])),mat.mass(mat.lo(wide[i]),mat.hi(wide[i+1])))
        assert A('6')<r-l<A('9')
        m=mat.span(mat.mass(mat.hi(Q[i]),mat.lo(Q[i+1])),mat.mass(mat.lo(Q[i]),mat.hi(Q[i+1])))
        assert m>A('3e-16')
        assert (mat.g(Q[i])+mat.g(Q[i+1]))/m<A('1.65')
        md=mat.g(Q[i+1])*X[i+1][1]-mat.g(Q[i])*X[i][1]
        assert abs(md)/m<A('2.3') and abs(md)/mass<A('2.3')
        assert sum(abs(v[1]) for v in row)<A('1.39')
        assert mass>A('1e-16') and abs(mass/trial-1)<A('.032')
        floor=floor.min(mat.lo(mass))
        assert abs(A(orig[i][0][1]))<2 and A('.209')+A('.0002')<A('.21')
        # Legendre derivative bound and monotonicity on a full panel.
        c=[x(B) for x in row]
        rem=sum(k*(k+1)//2*abs(v) for k,v in enumerate(c) if k>=2)
        assert c[1]>rem and 2*(c[1]+rem)<A('.036')*(Q[i+1]-Q[i])
        left=sum((-1)**k*v for k,v in enumerate(c))
        right=sum(c)
        assert left<right and abs(mat.span(left,right)-centers[i])<A('.209')
        assert r-l>6
        if i in (0,12):
            # Outward mean and centered moments by the Gaussian recurrence
            # and variation bounds in matrix67.panel.
            t=mat.panel(X[i],X[i+1],row,13,B)
            mu=(1 if i==12 else -1)*(t.mu+c[0])
            bstar=A('.039')/A('1.6')
            print('outer panel',i,'mean',mu.str(12),'sd',t.var.sqrt().str(12),'L4',t.m4.sqrt().sqrt().str(12))
            assert A('44.594699')<mu<A('44.625024')
            assert t.var<bstar**2 and t.m4<24*bstar**4
            assert abs(abs(centers[i])-mat.span(A('44.594699'),A('44.625024')))+A('.209')<A('.35')
        else:
            # At fixed rank the relative state speed is at most 1.35.
            assert A('1.39') + A('.036')*A('1.35') < A('1.46')
            assert A('1.46')*A('4e-8') < A('.001')
    print('PASS trial membership, mass floor',floor.str(12),'sum of cut density bounds',gsum.str(12))
