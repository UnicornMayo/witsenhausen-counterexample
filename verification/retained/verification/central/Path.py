"""Uniform positivity and a negative direction before pricing, Appendix F.2.

Use the degree-five enclosures from Bridge.py at 420-bit precision.
"""
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
import Bridge
from Bridge import A, V, N, data, panel, nrm, chord, hi
from Forms import edge, pivot


def outer_pairs(cuts):
    """Bound each extra pair when the two outer groups and cuts are fixed."""
    assert len(cuts) == 14
    # Check both wings for nonnegative phase. Reflection gives negative phase.
    for sign in (-1, 1):
        inner, outer = (cuts[2], cuts[1]) if sign < 0 else (cuts[-3], cuts[-2])
        assert inner.degree() <= 1 and outer.degree() <= 1
        for t in (-1, 1):
            assert 0 < sign*inner(t) < A('32.05')
            assert sign*outer(t) > A('40.29')
    assert ((A('40.29')**2-A('32.05')**2)/50).exp()-1 > A('11.5').exp()
    d = A('6.5')
    assert d**2 > 2*A('11.5') and d/2 + A('11.5')/d > 5
    assert (A('.461')*A('8.72')-A('.875'))*(A('8.72')-A('2.91')) < 19
    density = A('-12.5').exp()/(2*A.pi()).sqrt()
    assert density*(25/A('.285')+100*19**2/(6*d)) < A('.002')


def path(n, sign=1):
    """Order the cut variables x first, then the group variables z."""
    assert n in (9, 11, 13)
    cuts, profiles, basis = data(n == 9, sign)
    if n == 13:
        outer_pairs(cuts)
    start = (len(profiles) - n) // 2
    rows = [panel(cuts[i], cuts[i+1], profiles[i], basis)
            for i in range(start, start+n)]
    edges = [edge(rows[i], rows[i+1], V(cuts[start+i+1])) for i in range(n-1)]
    M = [[V() for j in range(2*n-1)] for i in range(2*n-1)]

    # A dictionary represents the linear form sum_i coeff[i] * variable_i.
    def bilinear(a, b, c):
        # Add 2*c*a*b symmetrically.
        for i, u in a.items():
            for j, v in b.items():
                M[i][j] += u*v*c
                M[j][i] += u*v*c

    def square(a, c):
        bilinear(a, a, c/2)

    def scale(a, c):
        return {i: u*c for i, u in a.items()}

    def add(a, b):
        return {i: a.get(i,0) + b.get(i,0) for i in a.keys() | b.keys()}

    z = [{n-1+i: A(1)} for i in range(n)]
    theta = [{} for _ in range(n)]
    for i, e in enumerate(edges):
        square({i: A(1)}, A('.9015'))
        # wl*x_i=f_i/sqrt(m_i), wr*x_i=f_i/sqrt(m_{i+1}).
        theta[i][i] = e['wl']
        theta[i+1][i] = -e['wr']
        # Transport part of -10 B dot z via the panel mean motion.
        H = rows[i]['h'] * (1 - rows[i]['a1'])
        J = rows[i+1]['h'] * (1 + rows[i+1]['a1'])
        bilinear({i: e['wl']*H}, z[i], A('-.2'))
        bilinear({i: e['wr']*J}, z[i+1], A('-.2'))
    for group, motion in zip(z, theta):
        square(group, A(10)/11)
        square(motion, A('-.015'))
    for i, e in enumerate(edges):
        l, r = e['lf'], e['rf']
        y = add(scale(theta[i+1],r), scale(theta[i],-l))
        vz = add(scale(z[i+1],r), scale(z[i],-l))
        mean = add(scale(z[i],e['ml']*l), scale(z[i+1],e['mr']*r))
        square(vz, A(25)/A('.285'))
        square(y, A('-1.5')*e['d'])
        bilinear(y, mean, A(5))
    reading = {i: edges[i]['r'] for i in range(n//2-2, n//2+2)}
    square(reading, A('.48'))
    for i in range(len(M)):
        for j in range(i):
            M[i][j] = M[j][i]
    return M, reading


def margins(M):
    """Pivots of the three degree-two Bernstein matrices."""
    def mat(f):
        return [[f(v) for v in row] for row in M]
    left = mat(lambda v: v.p(-1))
    right = mat(lambda v: v.p(1))
    middle = mat(lambda v: 2*v.p[0] - (v.p(-1) + v.p(1))/2)
    for i,row in enumerate(M):
        middle[i][i] -= 2*sum(nrm(chord(v.p).right_shift(1)) + v.r for v in row)
    return [pivot(P) for P in (left, middle, right)]


def common_margin(M):
    """A constant lower matrix for 13 groups, also valid on the inner 11."""
    assert len(M) == 25
    B = [[v.p[0] for v in row] for row in M]
    for i, row in enumerate(M):
        B[i][i] -= sum(nrm(v.p.right_shift(1)) + v.r for v in row)
    # The first 12 variables are cuts, then z_{-6}, ..., z_6.
    for i in (13, 23):  # z_{-5} and z_5
        B[i][i] -= A('.002')
    return pivot(B)


def witness(M, reading):
    """Upper bound for the unpriced quadratic form at one central direction."""
    n = (len(M)+1)//2
    pad = [0]*(n//2 - 2)
    u = pad + [1,3,3,1] + pad + pad + [1,2,3,2,1] + pad
    assert len(u) == len(M)
    value = sum(u[i]*u[j]*v for i,row in enumerate(M) for j,v in enumerate(row)
                if u[i]*u[j])
    pi = sum(u[i]*v for i,v in reading.items())
    value -= A('.48')*pi*pi
    return hi(value.p) + value.r


if __name__ == '__main__':
    assert N == 5
    print('Interpolation degree',N,'precision',Bridge.ctx.prec)
    M, reading = path(9)
    pivots = margins(M)
    upper = witness(M, reading)
    print('9 groups, left, middle, right least pivots', *(z.str(12) for z in pivots))
    print('9 groups, unpenalized direction upper bound', upper.str(12))
    assert all(v > A(s) for v,s in zip(pivots, ('.1376', '.0622', '.0259'), strict=True))
    assert upper < A('-3.55')
    M, reading = path(13)
    least = common_margin(M)
    upper = witness(M, reading)
    print('11 and 13 groups, common least pivot after outer pairs', least.str(12))
    print('11 and 13 groups, unpenalized direction upper bound', upper.str(12))
    assert least > A('.0233') and upper < A('-4.16')
    print('PASS four matrices for the three trials by restriction and reflection')
