#!/usr/bin/env python3
"""Numerical companion to the Witsenhausen supplement, in reading order.

Python 3.12, python-flint 0.9.0. Run python3 Supplement.py or select a
section, for example python3 Supplement.py S5.6. No input files required.

The table entries and cutoffs on the right are the stated targets.
Comparisons use exact fractions, integers or unrounded Arb enclosures.
The analytical reductions that justify testing these quantities are in
the paper and supplement. S2, S3.2–3 and S5.6 carry the computer-assisted
parts of the argument. The other routines audit intermediate arithmetic.
"""

import argparse
import operator
import re
from fractions import Fraction as F

import flint
from flint import arb as A, ctx, fmpq


UPPER = "0.166922310095540648"  # Theorem A, rounded up from the S2 bound
COUNTS = {}
DETAILS = False
# The default display follows the printed tables. --details exposes the
# intermediate arithmetic. Both modes execute exactly the same assertions.
SHOW = {
    "S1.1": ("F lower", "B_1("),
    "S1.2": ("left endpoint margin", "right endpoint margin"),
    "S1.3": ("B_2(", "balanced gaps"),
    "S3.1": ("p_0 cubic tangent", "R <= R_0"),
    "S3.4": ("gap from", "jump", "Full crossing", "Extra risk per"),
    "S4.1": ("displacement rate", "T(0.59)"),
    "S4.2": ("total two-gap",),
    "S4.3": ("pass 2, later mass",),
    "S4.4": (
        "variance, upper",
        "mean positive part, upper",
        "appended mean spacing",
        "stopping estimate",
    ),
    "S5.1": ("F(6.40,L_lower)", "least adjacent sum", "cross-term F"),
    "S5.2": ("minimum partial sum",),
    "S5.3": ("predictor slope", "combined strip"),
    "S5.4": (
        "early transfer",
        "late transfer",
        "late surplus",
        "[7.30,9] maximum absolute j",
        "[9,11.5] maximum absolute j",
        "[11.5,14] maximum absolute j",
        "[14,17] maximum absolute j",
    ),
    "S5.5": ("rho on", "maximum curvature loss"),
    "S5.7": ("three densities", "constant term per", "three-pair", "certified", "remaining", "RMS"),
}


# Each result has a section, a mathematical quantity and an independent target.
def as_ball(value):
    if isinstance(value, A):
        return value
    ratio = F(value)
    return A(fmpq(ratio.numerator, ratio.denominator))


def number(value, digits):
    if isinstance(value, int):
        return str(value)
    if isinstance(value, F) and value.denominator == 1:
        return str(value.numerator)
    return as_ball(value).str(digits)


def report(section, label, value, relation, target):
    test = {
        "<": operator.lt,
        ">": operator.gt,
        "<=": operator.le,
        ">=": operator.ge,
        "==": operator.eq,
    }[relation]
    if isinstance(value, float) or isinstance(target, float):
        raise TypeError("Use exact decimal strings or rational inputs")
    if isinstance(value, A):
        rhs = as_ball(target)
    else:
        value, rhs = F(value), F(target)
    if not test(value, rhs):
        raise AssertionError(f"{section} {label}: {value} failed {relation} {target}")
    COUNTS[section] = COUNTS.get(section, 0) + 1
    if not DETAILS and not label.startswith(SHOW.get(section, ("",))):
        return
    if relation == "==":
        result = f"= {target}  (exact)"
    else:
        digits = 43 if section == "S2" and str(target).startswith("0.1669") else 12
        result = f"{relation} {target}    computed {number(value, digits)}"
    line = f"  {section:<5} {label}  {result}"
    print(re.sub(r"(?<![\w.])\.(?=\d)", "0.", line), flush=True)


def heading(text):
    print("\n" + text + "\n" + "-" * len(text), flush=True)


def check_s1():
    """Finite inequalities used by the Gaussian comparisons in S1."""

    def test(label, value, relation, target):
        report(section, label, value, relation, target)

    section = "S1.1"
    for n, lo, hi in [(2, ".69314717", ".69314719"), (6, "1.79175946", "1.79175948")]:
        test(f"log {n}", A(n).log(), ">", lo)
        test(f"log {n}", A(n).log(), "<", hi)
    test("pi", A.pi(), ">", "3.14159")
    test("pi", A.pi(), "<", "3.14160")

    # Gaussian integration of h = 2 f_(1/4) + 5 f_1. Retain all four products.
    def quotient(d, w, c):
        D, t = d / 2, A(w).log() / 2

        def psi(alpha, R, chi):
            return (chi + R**2 / (2 * alpha)).exp() / alpha.sqrt()

        weights = [(2, A(1) / 4), (5, A(1))]
        num = den = A(0)
        for i, p in weights:
            num += i * (-p * t * t / (2 + 2 * p * D**2)).exp() / (1 + p * D**2).sqrt()
            for j, q in weights:
                beta = p + q
                alpha, chi = 1 + beta * D**2, (D**2 - beta * t * t) / 2
                r, s = (beta * t - 1) * D, (beta * t + 1) * D
                den += (
                    i
                    * j
                    * (
                        psi(alpha, r, chi)
                        + (psi(alpha, s, chi) + c * psi(alpha + 2, r, chi - D**2)) / w
                    )
                )
        return (d * num) ** 2 / den

    d0 = A(97) / 30
    for w, ds, b in [
        (1, "1.80", "-.365"),
        (1, "97/30", "-.0625"),
        (1, "4.20", ".0281"),
        (2, "4", ".349"),
        (6, "5.433", ".9394"),
    ]:
        d = d0 if ds == "97/30" else A(ds)
        Q = quotient(d, w, A(5).exp() if w == 6 else 0)
        test(f"F lower bound, w={w}, d={ds}", (Q / d).log() + d**2 / 8, ">", b)
    test("B_1(1.50), lower bound", quotient(A("1.50"), 1, 0), ">", ".6963")

    # I_j = a_j I_0 + b_j. The positive integral with j=0,1
    # gives two opposite signs when isolating I_0.
    def mills(x, j):
        terms = [(A(1), A(0)), (-x, A(1))]
        for n in range(1, 6 + j):
            terms.append(tuple(n * a - x * b for a, b in zip(terms[-2], terms[-1])))
        slope, intercept = [
            sum(c * u for c, u in zip((4, -12, 13, -6, 1), row)) for row in zip(*terms[2 + j :])
        ]
        assert (-1) ** j * slope > 0
        return -intercept / slope

    for lam, limit in [("2", ".62"), ("3", "1.031"), ("3.5", "1.149"), ("4", "1.24")]:
        x = (A(lam) - 1).sqrt()
        test(f"c_{lam}, lower bound", 4 * x * mills(x, 0) - 2, ">", limit)
    test("I_0(2), upper bound", mills(A(2), 1), "<", ".421403")

    section = "S1.2"
    # Interpolate F in squared separation before changing the weights.
    d1 = A("4.20")
    slope = A(".0906") / (d1 * d1 - d0 * d0)
    for ds, base, cap, bound in [
        ("3.75", "-.018", ".56", ".40"),
        ("4.125", ".0202", ".3013", ".661"),
    ]:
        d = A(ds)
        test(
            f"equal-weight interpolation at {ds}",
            slope * (d * d - d0 * d0) - A(".0625"),
            ">",
            base,
        )
        r = (5 - d * d / 4).exp() / 6
        test(f"r at {ds}", r, "<", 1)
        test(f"log(1+r) at {ds}", (1 + r).log(), "<", cap)
        L, l6 = A(cap), A(6).log()
        test(
            f"weighted interpolation at {ds}",
            A(base) + (l6 - L) / 2 - (l6 + L) ** 2 / (2 * (d * d + 4)),
            ">",
            bound,
        )

    def price(d, b):
        return d * (A(b) - d * d / 8).exp()

    for ds, b in [("3.75", ".40"), ("4.125", ".661")]:
        test(f"first weighted interval at {ds}", price(A(ds), b), ">", ".952")
    test(
        "largest target on first weighted interval", F("2.30") - F(".36") * F("3.75"), "<", ".952"
    )
    # For a finite interval the tangent minus the target is affine.
    # For an infinite one, check its left endpoint and asymptotic slope.
    for ds, b0, end, b1, point, target in [
        ("97/30", "-.0625", "4.20", ".0281", "3.90", "1.984"),
        ("4.20", ".0281", None, None, "4.36", "1.984"),
        ("4.125", ".661", "5.433", ".9394", "5.269", "2.30"),
        ("5.433", ".9394", None, None, "5.5635", "2.30"),
    ]:
        d, z = (d0 if ds == "97/30" else A(ds)), A(point)
        m = (A(b1) - A(b0)) / (A(end) ** 2 - d**2) if end else A(0)
        lam, intercept = A(".125") - m, A(b0) - m * d * d
        growth = (intercept - lam * z * z).exp()
        derivative = growth * (1 - 2 * lam * z * z)
        test(f"convexity at {point}, 2 lambda d^2", 2 * lam * z * z, ">", 3)
        test(f"left endpoint margin at {ds}", price(d, b0) - A(target) + A(".36") * d, ">", ".00002")
        for tag, x in [(ds, d)] + ([(end, A(end))] if end else []):
            test(
                f"tangent {point}, margin at {tag}",
                z * growth + derivative * (x - z) - A(target) + A(".36") * x,
                ">",
                ".00002",
            )
        if not end:
            test(f"tangent slope at {point}", derivative, ">", "-.36")
    y = (A(".028") - A(25) / 8).exp()
    slope = y * (1 - A(25) / 4)
    test(
        "quadratic wall, minimum tangent margin",
        5 * (y - slope) - A(".34") - (slope - A(".176")) ** 2 / A(".16"),
        ">",
        ".004",
    )
    test("B_1 at 1.80 from fixed row", price(A("1.8"), "-.365"), ">", ".82")
    test("B_1 at 97/30 from fixed row", price(d0, "-.0625"), ">", ".82")
    test("strict wall at 3.60, target", F("1.984") - F(".36") * F("3.60"), "==", ".688")
    test("B_1 at 4.20 from fixed row", price(d1, ".0281"), ">", ".476")

    section = "S1.3"
    test("Z_4(log 2), lower bound", 2 * A.pi().sqrt() * A(".349").exp(), ">", "5.02")
    test("B_2(4.03), lower bound", price(A("4.03"), ".349"), ">", ".750")
    x = F(6)
    test(
        "I_2(6) from I_4(6)>0",
        (1 + x * x) * (x**3 + 5 * x) / (x**4 + 6 * x * x + 3) - x,
        ">",
        ".00792",
    )
    b = 16 * (A(2).log() / 2).cosh() * (5 * A(".421403") - 2 - A(".00792") / 2) / A("5.02")
    test("second moment b, upper bound", b, "<", ".35")
    v = F(3, 4)
    test("v^3 (log M)' at 3/4, upper bound", v * v - 4 * v**4 + F(".35"), "<", 0)
    test("h, lower bound", 4 - F(".35") / (1 - F(1, 16)) ** 2 - 1 / (1 - F(1, 16)), ">", 2)

    def M(v):
        return v * ((4 * (1 - v * v) + A(".35") * (1 - 1 / (v * v))) / 2).exp()

    test("balanced gaps, mean of M(3/4), M(5/4)", (M(A(3) / 4) + M(A(5) / 4)) / 2, ">", "1.001")


def check_s2():
    """Full-line feasible cost via the seventeen central intervals (S2)."""
    from flint import arb_mat as Matrix

    # Exact integers in units of 10^(-42). The negative intervals follow by oddness.
    scale = 10**42
    # Positive endpoints, from the right end of the middle interval outward.
    Q = [
        3294624623518281664541576074825754099093245,
        9963610305449919893472390776757623084089743,
        16872317120805412764897238717884430121309915,
        24168841239031835651328414282595149502933185,
        31972096890738547892600753727540553899269200,
        40371663110923566402207624554933947971777705,
        49440084053553922175123082141934690628292378,
        59243290807288072666505794240911280586265920,
        69846101769551665935729591533499715702156185,
        81315093919510332334784047705331572384428767,
    ]
    # Each row lists coefficients of P_0 through P_18, the Legendre polynomials.
    C = [
        [0, 116991775063120694316976455967219314157030, 0, -33285965938246456363947963148018671915,
         0, 55661796521154773805491412568610207, 0, -46972638284550709720674910845635, 0,
         55532696363276510821717985020, 0, -35861645759107463989373336, 0, 1658773413674109884380,
         0, 90230839467748071736, 0, -253144181047747236, 0],
        [6568066237122616131496966631494027331615078, 117011774211715508789518414923075144246691,
         531322322247226742977534443252599956460, -29449199870088869204591876006570579613,
         -808876208209477875691222027599417190, 43962160525371832205363868834010583,
         1073228753266266855280982274728925, -32015188500601510157923502585914,
         -1202491204625818732095007406678, 47819783024982787606362898181,
         1147399650809417239172684160, -70873646003099715572096958, -961267859693751646191548,
         144398349804593513439932, 925734316846157116134, -278862770583945400606,
         -1611615468156409532, 525895369833560027, 4213063954468317],
        [13312176370484551007953333161016138635195619, 117712861703473242510165223692353255623597,
         996865262899461787400445689333043162825, -22838754380474686236487321821040760332,
         -1290312539279562958846347273189780133, 27617476138691660652792388828032281,
         1650810525619419166988349942134369, -18990236536419475907569653207003,
         -2426003043436040608865106959885, 34181283918400412941902340416,
         4460992123574702762832011250, -34454067234850493821103818, -8745999964310215520099743,
         -1288391175639609334100, 16670145720628885202389, 150389948633065199118,
         -30403349360535188833, -540852022769820170, 52433378282112809],
        [20387031158724668397704169934799977221649881, 120054136212921098509443896838080410271223,
         1424748382433271694572413789832551129421, -19828481161243047753880653098034681353,
         -1735032743386540966697562395177326788, 20215182209499488917493701776639103,
         2728406831694134881823775397844211, -2462215196594496855198884316250,
         -5222066149812276730286123505935, -54112120800352884231599381414,
         10129647606577667027528856818, 262497053162498037858023124, -17743133946045931910275104,
         -823120227644801095699412, 26577343282071935872414, 2201117282951368417619,
         -26828312080629254608, -5347489693031360895, -35488206601045562],
        [27918597068050021861946498656718996069604134, 124242515375631935157476722261184256742314,
         1889290209235595500096257421651173546727, -20844290628734246686734448812419606488,
         -2513081531098748490282493662765289730, 12844829992497038537157661561228090,
         4986241832922613140126708440482017, 56554763378062622230443970068484,
         -10527718227544358238689781655786, -330573570343139531199332868731,
         19572433943176437870634200708, 1219452955477894470582589649, -25877747393313417960468202,
         -3692487727444156520592594, -6300967469275842675356, 9731947511272424074406,
         216127098456704215307, -22111704611577747185, -1123838816778419319],
        [36005133679719548596038562821723083828005315, 129872498512914467239342704770060062488164,
         2441983905834837141762954039847356475369, -23310559444924877464448666210850960087,
         -3816054514772915544018071951022458410, -5796843484912726179590335503518310,
         9065407819546775372795867457066906, 214141225256724999193901199533132,
         -20626766389142028333716890075898, -1122365141092481235551716443837,
         34715339847333266079716564126, 4340028439275745295819361418, 412678120328593012312907,
         -13895141374568237863765511, -359506879018254957520802, 36324304696340136670350,
         2141658666579283980101, -65097423574883213578, -8775403035864470364],
        [44725016221952587408770320149635071551461499, 136514775007453536348948480622452096670073,
         3106207875424428766575847602248858040903, -25043972782336081805137233509578987683,
         -5817003091601220754175187430535103607, -49331821997310165990213661333251378,
         16140037680980855242871563626332304, 599744101493405307377523892113801,
         -38911912575422823496055037620240, -3319548229109846640504641081964,
         44657108289378946677463576111, 14052691556195670992191833486, 263674497477141064035097766,
         -47328004830613265506736749, -2558175358701004663342358, 110488754582893424391919,
         14059435238231363648204, 14531132315219484923, -49747713015237200871],
        [54146471164086519188605215369935999238254454, 143921756805749355622556305795088975666631,
         3897561753903767225755154582395280853219, -24374857180126832575733571289048803780,
         -8762697732388539312708262161051530402, -141815916493470388663504058223644244,
         27931496830334513533115364856106419, 1492088655019791676741805737508261,
         -67739295539286309049701980888269, -9069021854696301642574192646215,
         -20166550194344740232123906214, 41947955439669583260798544862,
         1673462674968217459528873291, -141192863252215865427841623, -13678570479303146778764022,
         180768206765380277246311, 76722734497605417746155, 2379179235062653666632,
         -185739128984549401161],
        [64334436186351773020275697356007782483567054, 151974828216950251884210967461282485407562,
         4833211030969295672525955872012468974938, -19480876910660236255109856154070918350,
         -12979667112069796125009261673185828941, -324474313554240350313740785236425985,
         46648098165526424757429509035440391, 3443827870692174507521174954316261,
         -101966508855271330698173118871625, -23168007637093908295044075419921,
         -434792506350770063412307623516, 114609127261486039863168501623,
         7695947136152733936499290017, -338456640565284108954760791, -62142061834907417227118967,
         -757148002184090664553280, 358994594380544235060067, 25020657733494390683895,
         -22727623134045640860],
        [75354304806448988421007593678399726069000000, 160623616337350040586855111456849630000000,
         5933455544796214944642288369293872000000, -8051094762598838742100613462033000000,
         -18880772966998940666739860575865000000, -664370010536471944021746256703000000,
         74803290535425351223223667371000000, 7497684431246334537987465137000000,
         -111264572654355370799634996000000, -55590012314900849805576551000000,
         -2094101615095293640929574000000, 282650683101910152943319000000,
         30002838184752215506968000000, -466019056914641845067400000, -247236111511097490398500000,
         -9719780141256249338800000, 1422586411060164470180000, 180576682594214880140000,
         6210798679607334606000],
    ]
    # Right exterior value at Q[-1]/scale. The exterior slope is 2*10^(-11).
    shift = 87118635408932285016604967512872413093730895
    slope = 2 * 10**31

    def legendre(u):
        p = [A(1), u]
        for j in range(1, 18):
            p.append(((2*j+1)*u*p[j] - j*p[j-1])/(j+1))
        return p


    def powers(x, n, start):
        row = [start]
        for _ in range(n-1):
            row.append(row[-1]*x)
        return row


    n, G, H = 80, 800, 80  # order, reciprocal mesh width, observation cutoff
    R, t = 65, A(1)/50
    pi = A.pi()
    norm = (2*pi).rsqrt()

    def phi(x):
        return norm*(-x*x/2).exp()

    assert len(C) == len(Q) == 10 and all(len(c) == 19 for c in C)
    assert all(c == 0 for c in C[0][::2])
    assert 0 < Q[0] and all(x < y for x,y in zip(Q, Q[1:]))
    assert 69*scale < Q[-2] < 70*scale and Q[-1] > 80*scale
    assert abs(shift) < Q[-1] + 10*scale and slope * 10**11 == 2 * scale
    assert sum(abs(v) for v in C[-1]) < Q[-2] + 10*scale
    assert sum(abs(v)*3**j for j,v in enumerate(C[-1])) < Q[-2] + 10*scale

    # The weights include the original Gaussian mass. The gain is calculated
    # only for the bounded central restriction. The fitted estimator on that
    # restriction is also admissible for the whole sender, including both tails.
    print("  S2    19 polynomial intervals in the Legendre basis, degree at most 18, exterior slope 2e-11")
    print("  S2    17 central intervals at original mass, 80 nodes each, observation mesh 1/800")
    if DETAILS:
        for i,q_i in enumerate(Q):
            print(f"  S2    q_{i} = {q_i}e-42")
        print(f"  S2    right exterior shift = {shift}e-42")
    # Gauss rule on the 17 inner intervals in the original Gaussian measure.
    rule = [A.legendre_p_root(n, k, weight=True) for k in range(n)]
    assert all(-1 < u < 1 and w > 0 for u,w in rule)
    assert all(rule[k][0] > rule[k+1][0] for k in range(n-1))
    nodes = [(u,w,legendre(u)) for u,w in rule]
    zero, atoms = A(0), []
    for i, row in enumerate(C[:-1]):
        l, r = (-Q[0] if i == 0 else Q[i-1]), Q[i]
        assert 0 < r-l < 11*scale and r < 70*scale
        assert sum(abs(v)*3**j for j,v in enumerate(row)) < R*scale
        assert sum(abs(v)*5**j for j,v in enumerate(row) if j) < scale
        mid, rad = A(l+r)/(2*scale), A(r-l)/(2*scale)
        for u,w,p in nodes:
            x = mid + rad*u
            v = sum(c*b for c,b in zip(row,p,strict=True))/scale
            m = w*rad*phi(x/5)/5
            assert abs(v) < R and m > 0
            zero += (1 if i == 0 else 2)*m*((v-x)**2/25 + v*v)
            atoms.append((v,m))
            if i:
                atoms.append((-v,m))
    assert len(atoms) == 17*n

    # At y=j/G, phi(y-v)=phi(y) exp(-v^2/2) exp(v/G)^j.
    # Block the positive lattice with j=B*i+k+1, 0 <= k < B.
    B = 250
    blocks, remainder = divmod(H*G, B)
    assert remainder == 0
    data = [(v,(v/G).exp(),m*(-v*v/2).exp()) for v,m in atoms]
    right = Matrix([powers(r,B,w*r) for v,r,w in data])
    left = [(v,r**B) for v,r,w in data]
    p = Matrix([powers(a,blocks,A(1)) for v,a in left]).transpose()*right
    q = Matrix([powers(a,blocks,v) for v,a in left]).transpose()*right
    gain = A(0)
    for i in range(blocks):
        for k in range(B):
            y = A(B*i+k+1)/G
            assert p[i,k] > 0
            gain += phi(y)*q[i,k]**2/p[i,k]
    gain *= A(2)/G

    # Uniform source, observation and omitted-state error bounds.
    assert R*t < pi/2
    assert (A(121)/50).exp()*norm/5 < 1 and A('0.5').exp()*norm < 1
    assert A('5.5')*(66**2 + A(147)**2/25) < 10**5
    assert A('5.5')*(2*R*66 + R**2) < 10**5
    assert (2 + A(10)/69)**2/25 + (1 + A(75)/69)**2 < 6
    source = A(17*(1+2*H)*8*10**5)/2**(2*n)
    strip = 2*R**2*(t*t/2).exp()/((R*t).cos()*((2*pi*t*G).exp()-1))
    h = A(69)/5
    tails = 300*((h/A(2).sqrt()).erfc()/2 + h*phi(h))
    report("S2", "omitted-state cost bound", tails, "<", "7.36e-39")
    report("S2", "observation integration error bound", strip, "<", "7e-40")
    report("S2", "initial-state integration error bound", source, "<", "1.5e-39")
    price = zero - gain
    report("S2", "quadrature before errors", price, "<", "0.166922310095540647682618268095950")
    upper = price + source + strip + tails
    report("S2", "upper estimate for J(A,g_A)", upper, "<", "0.166922310095540647682618268095951")
    assert upper < A(UPPER) < A("0.16692231009566")
    return upper


def check_s31():
    """Numerical steps in the unweighted and paired translation estimates."""

    def test(label, value, relation, target):
        report("S3.1", label, value, relation, target)

    t = F("1.8")
    test(
        "Type 2 cosine remainder, derivative upper bound", -F(".375") + F(".1125") * t * t, "<", 0
    )
    test(
        "Type 2 cosine remainder at 1.8",
        F(".5") - F(".375") * t + F(".0375") * t**3 - 9 * t**5 / 4480,
        ">",
        ".005",
    )
    T = F(".212")
    test("max a_(j+1)/a_j for j >= 4", T * 16 / 45, "<", ".076")
    test("geometric tail, linear coefficient", F(2, 3) + 3 * T / (8 * (1 - F(".076"))), "<", ".76")
    for t in [F(0), T]:
        test(
            f"sharp unweighted margin at T={t}",
            (1 - t / 2) * (1 + t - F(".32") * (1 + t) ** 2) - F(".5") - F(".76") * t,
            ">",
            0,
        )

    # The stationary-point comparison only needs numerical estimates at
    # the extrema of alpha, b, KT and q on 0 < t <= 0.46.
    def cubic_max(a):
        return (a / 24) ** 2 * (a / 3)  # maximum of t^2(a-16t)

    tmax = F(".46")
    test("minimum alpha at 1/16", A(16).log() - A("2.7"), ">", ".072")
    test("minimum b", 1 + (F("5.7") - 16 * tmax) * tmax**2, ">", 0)
    test("maximum b", 1 + cubic_max(F("5.7")), "<", "1.11")
    test("maximum q", tmax * tmax / 2, "<", ".106")
    q = A(".106")
    test("maximum (exp(q)-1)/q", (q.exp() - 1) / q, "<", "1.055")
    test("large observations, 3/(1-q)", 3 / (1 - q), "<", "3.4")
    test("W_0 at zeta=3.4", A("-1.8").exp(), ">", ".16")
    test("maximum KT", cubic_max(F("6.2")), "<", ".16")
    test("large observations, 1+T(-K)_+/6", 1 + tmax**2 * (16 * tmax - F("6.2")) / 6, "<", "1.062")
    test("H_* at h=1", 1 / A(".5").tanh() - 1, ">", "1.11")
    test("12(cosh(1)-1) for H_* bound", 12 * (A(1).cosh() - 1), "<", 7)
    test(
        "exceptional W_0 bound times exp(2.5)",
        cubic_max(A("5.7") - A(4) / 7) * A("2.5").exp(),
        "<",
        1,
    )
    # chi >= 15q when zeta >= 3.75. The coefficient of q^2 in
    # 2-2(1-q)exp(q) is bounded via 2 integral_0^q s exp(s) ds.
    test("chi^2/60 vs exponential remainder, coefficient margin", A(225) / 60 - q.exp(), ">", 0)
    test("L <= 0, minimum of 16/sqrt(2 zeta) + zeta/3", A(48) ** (A(2) / 3) / 2, ">", "5.2")
    test("L > 0, x upper bound", F("4.7") * 75 / 68, "<", "5.2")
    # In this strip x < 5.2, sqrt(2 zeta) lies between sqrt(7.5) and 4.
    test("b_1 lower bound", 16 - F(5, 9) * F("5.2") * 4, ">", 4)
    test("-b_1' upper bound", A(5) / 9 * (4 + A("5.2") / A("7.5").sqrt()), "<", 4)
    z = A("5.528")
    x = z - A("1.5")
    b1 = 16 - 5 * x * (2 * z).sqrt() / 9
    db1 = -5 * ((2 * z).sqrt() + x / (2 * z).sqrt()) / 9
    psi = (27 * (5 - 2 * z).exp() * b1 * b1 / 4) ** (A(1) / 3)
    diff = psi - (A("4.7") - 68 * x / 75)
    slope = (2 * db1 / b1 - 2) * psi / 3 + A(68) / 75
    test("Psi-L at 5.528", diff, ">", ".002")
    test("absolute slope of Psi-L at 5.528", abs(slope), "<", ".0002")
    test("Psi-L tangent, lower bound for 0 <= x <= 5.2", diff - A("5.2") * abs(slope), ">", 0)

    # When f'' decreases, the right endpoint suffices to place the tangent
    # below f globally. Bound its values at BOTH ends of the interval.
    def tangent(name, f, t, end, low, high, floor):
        t, end = A(t), A(end)
        y, dy = f(t)
        lo, hi = y - t * dy, y + (end - t) * dy
        test(name + " tangent minimum", min(lo, hi), ">", low)
        test(name + " tangent maximum", max(lo, hi), "<", high)
        test(name + " right endpoint", f(end)[0], ">", floor)
        assert F(floor) >= F(high)

    def exceptional(h):
        p, dp = A(".28") + 5 * h / 3, A(5) / 3
        return (
            A(".062") * (p / h) ** 2 - A("1.062") + 13 * p / 15 * (1 - h * h / 2),
            2 * A(".062") * (p / h) * (dp - p / h) / h
            + A(13) / 15 * (dp * (1 - h * h / 2) - h * p),
        )

    tangent("h=0.277", exceptional, ".277", "1", 0, ".001", ".001")

    # Small observations: ell <= 4q and W_0 >= e. The two factors
    # 1+ell-q/3 and 1+2(ell-q)/3 have product at least 1+1.5 ell-q.
    test("max 3h(1.055q-h^2/6)/q", 2 * A("1.055") * (2 * A("1.055") * q).sqrt(), "<", 1)
    test("other sign, max 3h(h^2/6-q)/q", (8 * q).sqrt(), "<", 1)
    test("coefficient in exp(q) T F - T M", F("1.055") * F("1.11") - F(2, 3), "<", ".51")
    test("TM/W_0 lower bound", 1 - cubic_max(A("6.2")) / A(1).exp(), ">", ".9")
    test("TM/W_0 upper bound", 1 + 2 * q * (2 + A("1.16")) / A(1).exp(), "<", "1.5")
    test("small observation product, linear margin", A(1) / 6 - 8 * q / 9, ">", 0)
    den = 1 - 4 * q / 6
    test("cosh estimate, linear coefficient", 1 / (6 * den) + 1 / den**2, "<", "1.5")
    test("squared exponential remainder", F("1.055") ** 2, "<", "1.115")
    test("small observation remainder / q^2", A("1.115") / (1 - q), "<", "1.25")
    test("cost of centering 1.25 q^2 per chi", A("1.25") * 3 * q / 8, "<", ".062")
    test("phi/M increasing, W_0/T-(1+zeta-K)", A(1).exp() / (2 * q) - A("4.16"), ">", 0)

    test("3 sin(0.73)", 3 * A(".73").sin(), ">", 2)
    kappa = 5 / (1 + 2 * (A(2) / 3).asin() / A.pi()) ** 2 - 1
    test("integral coefficient kappa", kappa, ">", "1.33")
    # The derivative comparison is weakest at 1/S=1.
    test("derivative margin in c(c+kappa)/S", 4 + F(".33") - F("2.885") * F("1.5"), ">", 0)
    test("constant margin in c(c+kappa)/S", F("2.33") - F("2.885") * F(".807"), ">", 0)
    test("r at 0.46", A("2.5") - A(".46").log(), ">", "3.2")
    test("K at 0.46", F("6.2") - 16 * tmax, ">", "-1.2")
    test("2R-S lower bound", 1 - A("5.4").log() / 2, ">", 0)
    test(
        "integrated paired-loss coefficient",
        A("2.124") * (A.pi() * A(-5).exp() / A("2.885")).sqrt(),
        "<",
        ".182",
    )

    # Exact coefficients of p_0(0.52-t+0.32t^3)-0.182b-0.001t.
    p = [F(".35"), F(".675"), F("3.45")]

    def product(u, v):
        coeff = [F(0)] * (len(u) + len(v) - 1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                coeff[i + j] += x * y
        return coeff

    coeff = product(p, [F(".52"), -1, 0, F(".32")])
    for i, x in enumerate([1, 0, F("5.7"), -16]):
        coeff[i] -= F(".182") * x
    coeff[1] -= F(".001")
    assert coeff[:2] == [0, 0]
    c0, c1, c2, c3 = coeff[2:]
    assert c2 > 0 and c3 > 0
    t = F(".3")
    y = c0 + t * (c1 + t * (c2 + t * c3))
    dy = c1 + t * (2 * c2 + 3 * t * c3)
    test("p_0 cubic tangent at left", y - t * dy, ">", 0)
    test("p_0 cubic tangent at right", y + (tmax - t) * dy, ">", 0)

    def first(t):
        e = (3 * t - A(".2")).exp()
        return A("14.5") * t - A("2.6") - t.log() - e, A("14.5") - 1 / t - 3 * e

    def second(t):
        R0 = A("2.6") - t.log() - A("1.5") * t
        alpha = A("-3.7") - t.log() + 16 * t
        p0 = A(".35") + A(".675") * t + A("3.45") * t * t
        dp = A(".675") + A("6.90") * t
        return alpha + A(".807") - p0 * p0 * R0, 16 - 1 / t - 2 * p0 * dp * R0 + p0 * p0 * (
            1 / t + A("1.5")
        )

    a0, a1, a2, a3, a4 = product(p, p)
    test("minimum R_0", A("2.6") - A(".46").log() - A("1.5") * A(".46"), ">", "2.68")
    test("third derivative, numerator upper bound", -2 * (1 - a0) + 2 * a2 * tmax**2, "<", 0)
    test("third derivative, remaining coefficient", 27 * a3 - 13 * a4, "<", 0)
    tangent("R <= R_0 at 0.09", first, ".09", ".46", ".02", ".11", "1.5")
    tangent("p_0^2 R_0 at 0.0736", second, ".0736", ".46", ".0007", ".005", ".048")
    # The preceding comparisons give J_rho/t <= t-0.32t^3 + 0.182b/p_0.
    test("J_rho/t upper envelope, constant term", F(".182") / p[0], "==", ".52")


def check_s323():
    """S3.2–S3.4. Enclose each price using dyadic integers, then solve the finite Bellman problem."""
    # Fixed dyadic enclosures. Only Python integers are needed by this backend.
    from fractions import Fraction as Q
    from math import isqrt, factorial
    from functools import lru_cache

    BITS = 208
    ONE = 1 << BITS

    def up(a, b):
        return -((-a) // b)

    class Dyadic:
        __slots__ = ("lo", "hi")

        def __init__(self, n):
            if type(n) is int:
                self.lo = self.hi = n * ONE
            elif isinstance(n, Q):
                self.lo = n.numerator * ONE // n.denominator
                self.hi = up(n.numerator * ONE, n.denominator)
            elif n == "0 +/- 1e-19":
                self.hi = up(ONE, 10**19)
                self.lo = -self.hi
            else:
                raise TypeError(n)

        @classmethod
        def box(cls, a, b):
            assert type(a) is int and type(b) is int and a <= b
            x = cls.__new__(cls)
            x.lo = a
            x.hi = b
            return x

        def __repr__(self):
            return f"[{self.lo},{self.hi}]*2^-{BITS}"

        def __neg__(self):
            return self.box(-self.hi, -self.lo)

        def __add__(self, y):
            if type(y) is int:
                return self.box(self.lo + y * ONE, self.hi + y * ONE)
            return self.box(self.lo + y.lo, self.hi + y.hi)

        __radd__ = __add__

        def __sub__(self, y):
            return self + (-y)

        def __rsub__(self, y):
            return y + (-self) if type(y) is not int else (-self) + y

        def __mul__(self, y):
            a, b = self.lo, self.hi
            if type(y) is int:
                return self.box(a * y, b * y) if y >= 0 else self.box(b * y, a * y)
            c, d = y.lo, y.hi
            P = (a * c, a * d, b * c, b * d)
            return self.box(min(P) >> BITS, -((-max(P)) >> BITS))

        __rmul__ = __mul__

        def __truediv__(self, y):
            if type(y) is int:
                if y < 0:
                    return (-self) / (-y)
                assert y > 0
                return self.box(self.lo // y, up(self.hi, y))
            if y.hi < 0:
                return (-self) / (-y)
            assert y.lo > 0
            return self.box(
                (self.lo << BITS) // (y.hi if self.lo >= 0 else y.lo),
                up(self.hi << BITS, y.lo if self.hi >= 0 else y.hi),
            )

        def __rtruediv__(self, y):
            return Dyadic(y) / self

        def __pow__(self, n):
            assert type(n) is int and n >= 0
            if n == 0:
                return Dyadic(1)
            if n == 1:
                return self
            if n == 2:
                return self * self
            y = self ** (n // 2)
            return y * y * self if n % 2 else y * y

        def __gt__(self, y):
            return self.lo > (y * ONE if type(y) is int else y.hi)

        def __lt__(self, y):
            return self.hi < (y * ONE if type(y) is int else y.lo)

        def __le__(self, y):
            return self.hi <= (y * ONE if type(y) is int else y.lo)

        def max(self, y):
            return self.box(max(self.lo, y.lo), max(self.hi, y.hi))

        def min(self, y):
            return self.box(min(self.lo, y.lo), min(self.hi, y.hi))

        def sqrt(self):
            assert self.lo >= 0
            return self.box(isqrt(self.lo << BITS), 1 + isqrt(self.hi << BITS))

        def unique_floor(self):
            assert self.lo // ONE == self.hi // ONE
            return self.lo // ONE

        def exp(self):
            # Positive inputs by a degree-27 Taylor polynomial. The tail is
            # at most 2(1/16)^28/28! below a single unit at the chosen scale.
            if self.hi < 0:
                return 1 / (-self).exp()
            a = max(abs(self.lo), abs(self.hi))
            n = max(0, a.bit_length() + 4 - BITS)
            x = self / (1 << n)
            assert max(abs(x.lo), abs(x.hi)) <= ONE // 16
            # Horner with a positive partial sum. Each step uses two
            # integer multiply-divides, including the division by j.
            u, v = ONE, ONE
            for j in range(27, 0, -1):
                assert u > 0
                u, v = (
                    ONE + x.lo * (v if x.lo < 0 else u) // (ONE * j),
                    ONE + up(x.hi * (u if x.hi < 0 else v), ONE * j),
                )
            e = self.box(u - 1, v + 1)
            for _ in range(n):
                e = e * e
            return e

        @staticmethod
        @lru_cache(None)
        def pi():
            def atan(a, n):
                y = Dyadic(1) / a
                z = y * y
                v = Dyadic(0)
                for j in range(n - 1, -1, -1):
                    v = Dyadic(1) / (2 * j + 1) - v * z
                assert ONE < (2 * n + 1) * a ** (2 * n + 1)
                return y * v + Dyadic.box(-1, 1)

            return 16 * atan(5, 46) - 4 * atan(239, 15)

    assert 2 * ONE < 16**28 * factorial(28)
    arb = Dyadic

    def unique_floor(x):
        return x.unique_floor()

    @lru_cache(None)
    def seed():
        """One enclosure of exp(-1/1152000000) for both lattices."""
        if arb is not Dyadic:
            return (-arb(1) / 1152000000).exp()
        z = Q(-1, 1152000000)
        upper = sum(z**j / factorial(j) for j in range(7))
        lower = upper + z**7 / factorial(7)
        return Dyadic.box(Dyadic(lower).lo, Dyadic(upper).hi)

    # Source costs and local site charges from the Appendix C graph.
    from functools import lru_cache

    S = 2 * 10**9
    LOW, HIGH = 34 * S // 100, 48 * S // 100
    L = 480
    A = tuple(range(25))
    C = (*range(22, 67, 4), 68)
    MARK = A + C
    N = len(MARK)
    H = len(A)
    FIRST, LAST = 72, 199

    def radius(n):
        # In units of 1/360. Use the larger incident error of this type.
        j = MARK[n if n == H - 1 or n == N - 1 else n + 1]
        return min(1800, max(1524, 1960 - 30 * j)) if n < H else 1644 - 5 * j

    def graph(t):
        """Store each vertex as (weight, radius, charge, left arm, right arm).
        Each arm contains capped prices, cumulative discounts from .48 and
        its signed discount from .34 on an exterior interval.
        """
        from array import array

        hats, weights, loss, full, rates = t

        def mu(i):
            return hats[abs(i)] if abs(i) <= 1600 else 0

        @lru_cache(None)
        def prices(n, tilt):
            if n < H:
                p = tuple(
                    min(
                        HIGH,
                        MARK[n] * (S // 200) + i * i * (S // 160000) - loss[n][abs(2 * i + tilt)],
                    )
                    for i in range(321)
                )
            else:
                p = tuple(min(HIGH, c) for c in full[n - H])
            assert min(p) >= -S // 100 and max(p[:16]) < 32 * S // 100
            assert min(p[269:]) > 32 * S // 100 and p[-1] == HIGH
            assert all(p[i] <= p[i + 1] for i in range(15, 320))
            return p

        def arm(i, n, side):
            p = prices(n, side * min(224, i) if n < H else 0)
            r = radius(n)
            counts = array("q", [0])
            discount = 0
            for j in range(1, 401):
                m = mu(4 * i + side * j)
                u = p[j] if j <= 320 else HIGH
                if j <= 320:
                    counts.append(counts[-1] + (HIGH - u) * m)
                cap = LOW + S * max(0, 2 * r - 9 * j) ** 2 // (25 * 720**2)
                discount += (LOW - min(u, cap)) * m
            return p, counts, discount

        sites = {}
        for i in range(L + 1):
            row = []
            for n, mark in enumerate(MARK):
                w = weights[n][i]
                assert w > 0
                cov = max(
                    abs(weights[m][i] - w) * abs(MARK[m] - mark) * (S // 800)
                    for m in range(max(0, n - 1), min(N, n + 2))
                    if (m < H) == (n < H)
                )
                l, r = arm(i, n, -1), arm(i, n, 1)
                assert l[0][0] == r[0][0]
                fee = l[0][0] * mu(4 * i) - w * mark * (S // 200) - cov
                row.append((w, radius(n), fee, l, r))
            sites[i] = row
            if i:
                sites[-i] = [(w, t, f, r, l) for w, t, f, l, r in row]
        before = {}
        total = 0
        for i in range(-L, L + 1):
            before[i] = total
            total += sum(mu(4 * i + k) for k in range(4))
        assert total < S
        report("S3.2", "scaled total weight", total, "==", 1999871702)
        return sites, before, total

    def edge(a, b, k, mass):
        """Cost of source nodes strictly between the two sites."""
        x, R, _, _, l = a
        y, T, _, r, _ = b
        if 18 * (k + 1) > R + T + 200:
            z = LOW * mass - l[2] - r[2]
        else:
            lo, hi = 15, 4 * k - 15
            p, q = l[0], r[0]
            while hi > lo + 1:
                t = (lo + hi) // 2
                if p[min(t, 320)] <= q[min(4 * k - t, 320)]:
                    lo = t
                else:
                    hi = t
            z = HIGH * mass - l[1][min(lo, 320)] - r[1][min(4 * k - hi, 320)]
        return z

    # Appendix C source integrals on the n/2000 lattice. No erfc evaluations.
    from fractions import Fraction as F

    M = 11012
    marks = (*range(25), *range(22, 67, 4), 68)

    def lower(x):
        return unique_floor(x * S)

    def lattice():
        # H_6 bound 48+15*8+45*2+15=273 using x^(2k)*exp(-x²/2)<=2^k*k!
        assert F(1, 5040) + F(1, 1440) + F(1, 1440) + F(1, 4320) < F(1, 480)
        # Use a 1/1000 grid plus the 800 odd hat abscissae.
        assert F(5507 * 273, 480 * 1000**7) < F(4, 10**18)
        h = 1 / arb(2000)
        r = seed() ** 144
        b = r * r
        c = b * b
        f = {0: 1 / (2 * arb.pi()).sqrt()}
        G = {0: arb(0)}
        err = 40 * arb("0 +/- 1e-19")
        area = arb(0)

        def correction(j, d):
            x = j * h
            return x * f[j] * (d**2 / 12 + d**4 * (3 - x * x) / 720)

        for n in range(0, M, 2):
            # At iteration n, r is exp(-(2n+1)h²/2).
            if n % 10 == 4 and n < 8000:
                f[n + 1] = f[n] * r
                G[n + 1] = (
                    area * h
                    + correction(n, 2 * h)
                    + h * (f[n] + f[n + 1]) / 2
                    + correction(n + 1, h)
                    - correction(n, h)
                    + err
                )
            f[n + 2] = f[n] * r * r * b
            area += f[n] + f[n + 2]
            r *= c
            G[n + 2] = area * h + correction(n + 2, 2 * h) + err
        return f, G

    def source():
        f, G = lattice()

        def g(n):
            return G[n] if n >= 0 else -G[-n]

        def hat(i):
            j = 5 * i

            def half(b):
                k = j + 5 * b
                return (1 + i * b) * b * (g(k) - g(j)) + 400 * (f[abs(k)] - f[j])

            return lower(half(-1) + (half(1) if i < 1600 else 0))

        def weight(n, m):
            r = (706 if n < 25 else 560) - 7 * m
            return [lower(g(20 * i + 2 * r) - g(20 * i - 2 * r)) for i in range(481)]

        hats = [hat(i) for i in range(1601)]
        W = [weight(n, m) for n, m in enumerate(marks)]
        assert 2 * sum(hats) - hats[0] == 1999871702
        assert W[-1][480] == 1365
        x = F(48, 1000)
        assert F(1, 2) / (1 - x / 3) < F(51, 100)
        assert (1 + x + F(51, 100) * x * x) * (1 + F(1, 1365)) < F(105, 100)
        report("S3.2", "smallest integer weight", W[-1][480], "==", 1365)
        report(
            "S3.2",
            "adjacent weight ratio",
            as_ball(".048").exp() * (1 + as_ball(1) / 1365),
            "<",
            "1.05",
        )
        return [hats, *W]

    # Single rational seed and short Taylor series. Same floors as direct generator.
    from functools import lru_cache

    unit = seed

    @lru_cache(None)
    def grid(N):
        def gaussian(r, last):
            out = [arb(1)]
            q = r * r
            for j in range(last):
                out.append(out[-1] * r)
                r *= q
            return out

        seed = unit() ** 625
        g = gaussian(seed**64, N * 10 + 480)
        e = 1 / seed**9216000
        pair = [(u / (1 + e * u * u), u) for u in g]
        damping = gaussian(seed**11, N)
        return pair, damping, (2 * arb.pi()).sqrt()

    def samples(k, N=32, scale=S):
        assert 72 <= k <= 160 and N >= 0
        pair, damping, normal = grid(N)
        D = arb(k) / 20
        s = (1 + arb(40) / (k - 1)).max(arb(k + 1) / 80 - arb(40) / (k + 1))
        alpha = (11 * (1 + s) ** 2 - 10) / 32000
        assert 0 < alpha and alpha < 1
        q = arb(1)
        upper = arb(1)
        for j in range(1, 7):
            q *= -alpha / j
            upper += q
        lower = upper - q * alpha / 7
        factor = scale * D * D * 20000 / (20001 * 12 * normal)
        out = []
        for n in range(-N, N + 1):
            masked, full = pair[abs(n * 10 + k * 3)]
            a = factor * damping[abs(n)]
            lo = (unique_floor(a * masked * lower), unique_floor(a * full * lower))
            hi = (unique_floor(a * masked * upper), unique_floor(a * full * upper))
            assert 0 <= lo[0] <= lo[1] and lo == hi
            out.append(lo)
        return out

    # Exact cubic prices. The endpoint switch is computed once per mark.
    from hashlib import sha256

    def prices():
        roots = 0

        def row(q, r, n, d, scale, step, length):
            nonlocal roots
            T = Q(n, d)
            assert q > r * T
            t = min(T, (q - r * T) / (2 * r))
            I = t * (2 * q - 3 * r * t)
            end = (I.numerator - 1) // (I.denominator * step)
            vals = [0]
            for j in range(1, min(length - 1, end) + 1):
                D = q * q - 3 * r * step * j
                assert D > 0
                z = S * (q**3 - 3 * q * D) + 1 + isqrt(4 * S * S * D**3 - 1)
                vals.append(-(-z // (27 * scale * r * r)))
                roots += 1
            for j in range(len(vals), length):
                z = S * n * (step * j * d * d - n * (q * d - r * n))
                vals.append(-(-z // (scale * d**3)))
            return vals

        gain = [row(2078 + 57 * m, 1040 + 160 * m, 23, 50, 2000, 1, 865) for m in A]
        full = []
        for m in C:
            r = 1031 - 15 * m
            vals = row(240 + 3 * r, r, 9, 5, 6000, 6, 321)
            full.append(
                [
                    j * j * (S // 160000) + min(31 * S // 100, m * (S // 200) - v)
                    for j, v in enumerate(vals)
                ]
            )

        def digest(rows):
            return sha256("".join(" ".join(map(str, r)) + "\n" for r in rows).encode()).hexdigest()

        assert digest(gain) == "1eed343d029f77da7935431eafb7c1e22cd7745d80e41449b7276a5475cbf131"
        assert digest(full) == "77bb5731de509b734051ebfcd8693bac56077afd9363809b9750f0233201a323"

        return gain + full

    def check_constants():
        a = Q(".04")
        h0 = Q(15, 80)
        tau = Q("1.4")
        T = Q(".46")
        assert Q(".31") + a * h0 * h0 < Q(".32")
        for x in (Q(0), Q(".12")):
            for t in (h0, T):
                assert (Q("1.039") + Q("5.7") * x) * t - (Q(".52") + 16 * x) * t * t > 2 * a * (
                    T + tau
                )
        assert 1 + (Q("5.7") - 16 * T) * T * T > 0
        c = Q("1.039") - Q(".52") * T
        assert c == Q(".7998")
        assert -((2 * a * tau) ** 2) / (4 * (c - a)) > Q("-.01")
        den = a + Q(".60") * (Q("1.031") / 3 - Q(".11"))
        assert den == Q(".1802")
        for h, bar in [(Q(269, 80), Q(".32")), (Q(280, 80), Q(".34")), (Q(4), Q(".48"))]:
            vals = [
                Q(".31") + a * h * h,
                a * h * h - (a * (h + tau)) ** 2 / c,
                Q(".11") + a * h * h - (a * h) ** 2 / den,
                Q(".34") + a * (h - Q("1.8")) ** 2,
            ]
            assert min(vals) > bar + Q(1, S)

    # Equal mesh quadrature for the harmonic likelihood. All costs integral.
    WIDTH = 65

    def outward(x, y, upper):
        # dyadic grid of 32 subintervals per octave
        if x < y:
            b, a = outward(y, x, not upper)
            return a, b
        k = (x // y).bit_length() - 1
        v = y << k
        a = (32 * x + (v - 1 if upper else 0)) // v
        return a << k, 32

    class Rate:
        def __init__(self, grid):
            self.terms = []
            for mask in range(4):
                terms = [(L[mask % 2], R[mask // 2]) for L, R in zip(grid, reversed(grid))]
                assert len(terms) == WIDTH
                assert all(a > 0 and b > 0 for a, b in terms)
                self.terms.append([(a, b, a * b) for a, b in terms if a and b])

        @lru_cache(None)
        def __call__(self, x, y, lc, rc):
            xy = x * y
            return sum(xy * z // (x * a + y * b) for a, b, z in self.terms[lc + 2 * rc])

    def build():
        src = source()
        check_constants()
        g = prices()
        grid = [samples(k) for k in range(72, 160)]
        return src[0], src[1:], g[:25], g[25:], [Rate(u) for u in grid]

    # Exact grouped forward sweep for the Appendix C integer graph.
    from itertools import accumulate
    from bisect import bisect_left
    from fractions import Fraction

    def priced(i, j, k, mass, row, lc, rc):
        base = row(i[0], j[0], lc, rc)
        return edge(i, j, k, mass) + base

    R = [radius(n) for n in range(N)]
    assert R == sorted(R, reverse=True)
    KNOTS = list(range(32, 49))
    UNIT = S // 100

    def discounts(sites, hats):
        # d[i][t][m] discounts of the right arm. Use reflection for left arms.
        running = [0]
        for i in range(-4 * L - 321, 4 * L + 322):
            running.append(running[-1] + (hats[abs(i)] if abs(i) <= 1600 else 0))
        d = {}
        for i in range(-L, L + 1):
            r = 4 * i + 4 * L + 322
            vals = [[0] * N for _ in KNOTS]
            for m, a in enumerate(sites[i]):
                p, discount, wing = a[4]
                for t, c in enumerate(KNOTS):
                    # The first 15 offsets are cheaper than every cap.
                    h = bisect_left(p, c * UNIT, 16) - 1
                    vals[t][m] = discount[h] - (HIGH - c * UNIT) * (running[r + h] - running[r])
            d[i] = vals + [[a[4][2] for a in sites[i]]]
        return d

    def solve(t, warm=2, probe=1, small=1):
        hats, weights, _, _, rates = t
        sites, before, total = graph(t)
        cuts = {
            k: [sum(18 * (k + 1) <= a + b + 200 for a in R) for b in R] for k in range(160, 200)
        }
        W = {i: [a[0] for a in sites[i]] for i in sites}
        for w in W.values():
            assert all(w[n] > w[n + 1] for n in range(N - 1) if n != H - 1)
        D = discounts(sites, hats)
        empty = total * LOW
        delta = (S - total) * (S // 100) + S * S // 40000 + S * S // 640000
        start = 0
        best = empty
        prefix, finish = {}, {}
        bad = 10**20  # Sentinel. The final strict improvement and its witness are checked.
        witness = None
        hp, ls = {}, {}
        F = {}
        order = sorted(range(FIRST, 160), key=lambda k: abs(k - 130))
        direct = nh = nl = blocks = covered = fine = terms = checks = seeds = 0
        prior = [None] * N

        def block(l, r, g, h):
            nonlocal direct, blocks, covered, fine, terms, checks
            if (r - l + 1) * (h - g + 1) <= small:
                for n in range(l, r + 1):
                    for m in range(g, h + 1):
                        direct += 1
                        relax(n, m)
                return
            blocks += 1
            x0, x1, y0, y1 = X[r], X[l], Y[h], Y[g]
            lc, rc = l >= H, g >= H
            p, q = outward(x1, y0, True)
            r0, s0 = outward(x0, y1, False)
            assert p * y0 >= q * x1 and r0 * y1 <= s0 * x0 and p * s0 > q * r0
            x1, y0, x0, y1 = p, q, r0, s0
            u = row(x1, y0, lc, rc)
            v = row(x0, y1, lc, rc)
            denominator = x1 * y1 - x0 * y0
            a = (u * y1 - v * y0) // denominator
            b = (v * x1 - u * x0) // denominator

            cutoff = -1 if test and i <= 0 and lc else limit

            def bound(s, c):
                nonlocal terms, checks
                A, B = U[s], V[s]
                v = min(A[n] + a * X[n] for n in range(l, r + 1))
                w = min(
                    b * Y[m]
                    - B[m]
                    - (
                        max(inc[m], bad - tail[m])
                        if m > cutoff
                        else max(inc[m], target - tail[m])
                        if target
                        else inc[m]
                    )
                    for m in range(g, h + 1)
                )
                terms += r - l + h - g + 2
                checks += 1
                return v + w + c * mass >= 65

            if 18 * (k + 1) <= R[r] + R[h] + 200 or bound(-1, LOW):
                if 18 * (k + 1) > R[l] + R[g] + 200:
                    covered += (r - l + 1) * (h - g + 1)
                    fine += 1
                    return
                d = min(2 * k, 320)
                c = max(
                    32, (I[(l + r) // 2][4][0][d] + J[(g + h) // 2][3][0][d] + UNIT) // (2 * UNIT)
                )
                if bound(c - 32, c * UNIT):
                    covered += (r - l + 1) * (h - g + 1)
                    fine += 1
                    return
                for k1 in range(1, probe + 1):
                    if (c - k1 >= 32 and bound(c - k1 - 32, (c - k1) * UNIT)) or (
                        c + k1 <= 48 and bound(c + k1 - 32, (c + k1) * UNIT)
                    ):
                        covered += (r - l + 1) * (h - g + 1)
                        fine += 1
                        return
            if r - l >= h - g:
                mid = (l + r) // 2
                block(l, mid, g, h)
                block(mid + 1, r, g, h)
            else:
                mid = (g + h) // 2
                block(l, r, g, mid)
                block(l, r, mid + 1, h)

        def relax(n, m):
            nonlocal bad, witness
            q = prefix[i][n] + priced(I[n], J[m], k, mass, row, n >= H, m >= H)
            if target:
                assert q + tail[m] >= target
            if q < inc[m]:
                inc[m] = q
                arg[m] = (k, n)
            if test and (m > limit or (i <= 0 and n >= H)) and q + tail[m] < bad:
                bad, witness = q + tail[m], (i, n, j, m)

        for j in range(-L, L + 1):
            if j - 200 >= -L:
                start = min(start, finish[j - 200] - empty)
            J = sites[j]
            V = D[-j]
            Y = W[j]
            inc = [start + LOW * before[j] - b[3][2] for b in J]
            arg = [None] * N
            tail = prefix[-j] if j > 0 else None
            for k in range(160, min(LAST, j + L) + 1):
                i = j - k
                mass = before[j] - before[i] - (hats[abs(4 * i)] if abs(i) <= 400 else 0)
                for m, u in enumerate(cuts[k]):
                    arm = J[m][3]
                    if u:
                        q, n = hp[i][u - 1]
                        q += HIGH * mass - arm[1][320]
                        nh += 1
                    if u < N:
                        z, v = ls[i][u]
                        z += LOW * mass - arm[2]
                        nl += 1
                        if not u or z < q:
                            q, n = z, v
                    if q < inc[m]:
                        inc[m] = q
                    if j > 0 and i <= 150 and q + tail[m] < bad:
                        bad, witness = q + tail[m], (i, n, j, m)
            if warm:
                # Any feasible incumbent suffices. Previous minimizers only guide the order.
                for m, prev in enumerate(prior):
                    if prev is None:
                        continue
                    pk, n = prev
                    for k in range(pk, min(160, pk + warm)):
                        i = j - k
                        z = before[j] - before[i] - (hats[abs(4 * i)] if abs(i) <= 400 else 0)
                        q = prefix[i][n] + priced(
                            sites[i][n], J[m], k, z, rates[k - FIRST], n >= H, m >= H
                        )
                        seeds += 1
                        if q < inc[m]:
                            inc[m] = q
                            arg[m] = (k, n)
            for k in order:
                i = j - k
                if i < -L:
                    continue
                row = rates[k - FIRST]
                mass = before[j] - before[i] - (hats[abs(4 * i)] if abs(i) <= 400 else 0)
                test = j > 0 and i <= 150
                limit = N
                target = 0
                if test:
                    # Net prices in millionths for four classes of prescribed gaps.
                    p = (
                        (167030 if k <= 126 else 166900 if k == 127 else 0)
                        if i <= 95
                        else (166934 if k <= 123 else 166850 if k == 124 else 0)
                    )
                    if p:
                        target = p * (S * S // 10**6) + delta
                    limit = H - 1 if i <= 95 else H if i <= 120 else H + 2
                    if (
                        not (123 if i <= 120 else 117)
                        <= k
                        <= (137 if i <= 0 else 143 if i <= 120 else 150)
                    ):
                        limit = -1
                X = W[i]
                I = sites[i]
                U = F[i]
                if k >= 84:
                    block(0, H - 1, 0, H - 1)
                    block(0, H - 1, H, N - 1)
                    block(H, N - 1, 0, H - 1)
                block(H, N - 1, H, N - 1)
            prior = arg
            P = prefix[j] = [v + b[2] for v, b in zip(inc, J)]
            if j + 72 <= L:
                F[j] = [[v - r for v, r in zip(P, ds)] for ds in D[j]]
            if j + 160 <= L:
                hp[j] = list(accumulate(((P[n] - J[n][4][1][320], n) for n in range(N)), min))
                ls[j] = list(
                    accumulate(((P[n] - J[n][4][2], n) for n in reversed(range(N))), min)
                )[::-1]
            wing = LOW * (total - before[j] - (hats[abs(4 * j)] if abs(j) <= 400 else 0))
            finish[j] = wing + min(v - b[4][2] for v, b in zip(P, J))
            best = min(best, finish[j])
        span = min(empty, min(finish[i] for i in range(-L, 151)))
        left = list(accumulate((finish[i] for i in range(-L, 151)), min))
        long = min(left[min(j - 200, 150) + L] + finish[-j] - empty for j in range(L + 1))
        delta = (S - total) * (S // 100) + S * S // 40000 + S * S // 640000
        net = tuple(v - delta for v in (best, span, long, bad))
        assert (
            witness is not None
            and direct + covered + (199 - 160 + 1) * (961 * 2 - 199 - 160) // 2 * N * N
            == 139061266
        )
        report(
            "S3.3",
            "transitions across 72 to 199 steps",
            direct + covered + 40 * (961 * 2 - 199 - 160) // 2 * N * N,
            "==",
            139061266,
        )
        report(
            "S3.3", "prefix and suffix", 40 * (961 * 2 - 199 - 160) // 2 * N * N, "==", 45139440
        )
        for name, actual, expected in [
            ("grouped transitions", covered, 93795715),
            ("rectangles", fine, 492260),
            ("singletons", direct, 126111),
            ("initial candidates", seeds, 47958),
            ("distinct overlap evaluations", Rate.__call__.cache_info().misses, 318761),
        ]:
            report("S3.3", name, actual, "==", expected)
        for name, value, stated in zip(
            ("all paths M", "span failure", "gap over 199", "tested gap up to 199"),
            net,
            (
                "0.1665333834297198835",
                "0.16760189757844991725",
                "0.16730403489807779975",
                "0.1670340399629289185",
            ),
        ):
            report("S3.3", name, Fraction(value, S * S), "==", stated)
        M, V = net[0], min(net[1:])
        upper = 16692231009566 * (S * S // 10**14)
        probability = Fraction(V - upper, V - M)
        report("S3.3", "passing probability", probability, ">", "0.2231")
        assert M < upper < V and M > S * S * 1665 // 10000 and V > S * S * 167 // 1000
        assert net == (
            666133533718879534,
            670407590313799669,
            669216139592311199,
            668136159851715674,
        )
        assert probability > Fraction(2231, 10000) and upper - M < Fraction(389, 10**6) * S * S

        assert direct + covered == 93921826 and nh == 1024543 and nl == 895011
        # Every failed short edge has net cost >= V, which dominates all four
        # targets. All nonfailing edges were checked directly against the targets.
        assert V * 10**6 >= 167030 * S * S
        for m, p, q, h, s, jump in [
            (126, 167030, 166900, 35, 955, 601),
            (123, 166934, 166850, 75, 953, 577),
        ]:
            d = (m + Fraction(p * S * S - upper * 10**6, (p - q) * S * S)) / 20
            assert d > Fraction(6341 if m == 126 else 6156, 1000)
            assert Fraction(s, 1000) * (d - Fraction(h, 760)) > Fraction(jump, 100)
            report(
                "S3.4",
                f"gap from thresholds {p / 10**6:.6f}, {q / 10**6:.6f}",
                d,
                ">",
                "6.341" if m == 126 else "6.156",
            )
            report(
                "S3.4",
                "jump",
                Fraction(s, 1000) * (d - Fraction(h, 760)),
                ">",
                "6.01" if m == 126 else "5.77",
            )
        return Fraction(M, S * S), Fraction(V, S * S)

    return solve(build())


def check_crossings():
    """S3.4. Nonadjacent risk, jump sizes and full crossings."""

    def test(label, value, relation, target):
        report("S3.4", label, value, relation, target)

    s = F("6.156")
    ratio = as_ball(F(3, 2)) * as_ball(-5 * s * s / 8).exp()
    test("Extra risk, geometric ratio at lag 2", ratio, "<", 1)
    risk = (2 * A.pi()).sqrt() * as_ball(s) * as_ball(-s * s / 2).exp() / (1 - ratio)
    test("Extra risk per site", risk, "<", "1e-7")

    # Write I_j(x) = a I_0(x) + b. Positivity of I_10 and I_11
    # determines the lower and upper Mills bounds in that order.
    def mills(x):
        a, b, c, d = F(1), F(0), -x, F(1)
        for j in range(1, 11):
            a, b, c, d = c, d, j * a - x * c, j * b - x * d
        if not (a > 0 and c < 0):
            raise ArithmeticError("Unexpected signs in I_10 and I_11")
        return -b / a, -d / c

    w = F("8.76")

    def mean(label, upper):
        t = F(label)
        r = as_ball(-w * (2 * t + w) / 50).exp()
        # Upper mean uses a lower denominator, and conversely.
        den = as_ball(mills(t / 5)[not upper]) - r * as_ball(mills((t + w) / 5)[upper])
        test(f"M({label}) denominator", den, ">", 0)
        return 5 * (1 - r) / den

    high, low = mean("21.81", True), mean("13.05", False)
    test("Conditional mean M(21.81)", high, "<", "22.859")
    test("Conditional mean M(13.05)", low, ">", "14.604")
    test("Conditional mean difference", high - low, "<", "8.26")
    test("Minimizing jump size", F("6.4") - F(".047") * F("8.26"), ">", "6.01")

    gap = s - F("7.50") / 76
    test(
        "Best-response jump", (1 - F(".098") * F(".45") - F(".133") * F(".55")) * gap, ">", "5.34"
    )
    test("Jump flanking nearest center", F(".902") * (F("6.341") - F("3.50") / 76), ">", "5.67")
    gamma0 = 1 / (50 * A.pi()).sqrt()
    test("Peak density gamma(0)", gamma0, "<", ".07979")
    test("Cost slack U_0 - lower bound", F(".16692231009566") - F(".1669091"), "<", ".000013211")
    factor = 2 * F(".000013211") / (F(".04") * F("5.34"))
    test("Euclidean norm of crossing masses", as_ball(factor * F(".07979")).sqrt(), "<", ".00321")
    test("Consecutive switch separation", gap - F(".90"), ">", 5)
    test("Density sum D from two pairs", 4 * gamma0 * A("-0.5").exp(), "<", ".194")
    test("Full crossing union bound", as_ball(factor * F(".194")).sqrt(), "<", ".00500")


def check_s4():
    """Reproduce the scalar tests in S4 using the endpoint reductions proved there."""
    from flint import fmpq, fmpq_poly as Poly
    from math import factorial

    def q(x):
        return fmpq(str(F(x)))

    def ball(x):
        return A(q(x))

    def test(label, value, relation, target):
        if isinstance(value, fmpq):
            value = F(str(value))
        report(sec, label, value, relation, target)

    def series(x, n):
        return sum(x**i / factorial(i) for i in range(n + 1))

    # S4.1. A list stores ascending powers of z with coefficients in Q[t].
    sec = "S4.1"

    def add(*terms):
        return [
            sum((v[i] for v in terms if i < len(v)), Poly([])) for i in range(max(map(len, terms)))
        ]

    def mul(left, *terms):
        for right in terms:
            product = [Poly([]) for _ in range(len(left) + len(right) - 1)]
            for i, x in enumerate(left):
                for j, y in enumerate(right):
                    product[i + j] += x * y
            left = product
        return left

    def mean(coeff, shift):
        moments = [Poly([1]), shift]
        for j in range(1, len(coeff) - 1):
            moments.append(shift * moments[j] + j * moments[j - 1])
        return sum(x * y for x, y in zip(coeff, moments))

    test("C2/(t chi) lower bound", 3 - ball("1.5") / A(1).exp(), ">", "2.4")
    test("exp(u/2) tail coefficient", 1 / (8 * (1 - F("1.21") / 6)), "<", ".25")
    test("exp(u) tail coefficient", 1 / (24 * (1 - F("1.21") / 5)), "<", "0.0625")
    t = Poly([0, 1])
    u = t * t
    b = (1 - u / 2) ** 2
    g = [(q(".52") + q(".06") * u) * t, q(".49") + q(".09") * u, 0, q("-.053"), 0, q(".0017")]
    # Split C1, C2 and C1-C2*q at powers 0,1 of chi.
    c1, c2 = [[1, t], [-b]], [[0, 1], [3 * t, -b]]
    diff = [add(c1[j], [-v for v in mul(g, c2[j])]) for j in (0, 1)]
    base = [mul([t], g, add(c1[j], diff[j])) for j in (0, 1)]
    p0 = add(base[0], mul([q("5/6")], diff[0], diff[1]))
    p1 = add(base[1], mul([q("5/12")], diff[1], diff[1]))
    pm = mul([q("5/12")], diff[0], diff[0])
    cost = mean(p0, Poly([])) + mean(p1, -t) + (series(u, 3) + u**4 / 16) * mean(pm, t)
    assert cost[0] == 0 and all(cost[j] == 0 for j in range(1, len(cost), 2))
    # t now stands for the argument u of P.
    P = 2 - q(".17") * (3 + (1 - t / 2) ** 2) - Poly([cost[i] for i in range(2, len(cost), 2)])
    coeff = [
        15902370960,
        -1969256340,
        -1346833060,
        -319673945,
        213663830,
        -46515897,
        -19079032,
        -14994887,
        -463250,
        -4335,
    ]
    scaled = P * 28800000000
    assert len(scaled) == len(coeff)
    for j, x in enumerate(coeff):
        test(f"28800000000 P, coefficient {j}", scaled[j], "==", x)
    dp = scaled.derivative()
    curvature = 3 * dp + 2 * t * dp.derivative()
    assert all((x > 0 if j == 3 else x < 0) for j, x in enumerate(curvature.coeffs()))
    test(
        "Psi concavity, discriminant", curvature[3] ** 2 - 4 * curvature[2] * curvature[4], "<", 0
    )
    r = F(".59")
    test("P(0.59^2)", P(q(r * r)), ">", ".5223")
    test("P(1.21)", P(q("1.21")), ">", ".3888")
    test("b at t=0.59", (1 - r * r / 2) ** 2, ">=", ".68")
    test("Psi(0.59)", q(r) * P(q(r * r)), ">", ".308")
    test("Psi(1.10)", q("1.1") * P(q("1.21")), ">", ".4226")
    for risk_bound, rate in [(".11", ".098"), (".17", ".133")]:
        derivative = F(".5223") + F("3.68") * (F(".17") - F(risk_bound))
        test(
            "displacement rate at e0=" + risk_bound, F(".08") / (F(".08") + derivative), "<", rate
        )
    a, Dmax = F(".04"), F("8.06")
    test("monotonicity in d", a * F("2.10") ** 2, ">", ".17")
    test("risk at 0.59", r * r - r**4, ">", ".17")
    test("first slope bound", F(".352") - 2 * a * r, "<", ".305")
    test("second slope bound", a * (Dmax - r), "<", ".299")
    test("lower risk endpoint at s=1.10", a * (Dmax - F("1.10")), "<", ".4226")

    # Alternating sums enclose cos(sqrt(k)x) and sin(sqrt(k)x)/sqrt(k).
    def trig(k, x):
        z = -k * x * x
        assert abs(z) < 2
        c = sum(z**j / factorial(2 * j) for j in range(6))
        s = x * sum(z**j / factorial(2 * j + 1) for j in range(6))
        return c, c + z**6 / factorial(12), s, s + x * z**6 / factorial(13)

    def risk(x):
        return F(".17") + a * x * (F("8.80") - x)

    c0, c1, s0, s1 = trig(2, F(".40"))
    test("minimum Q double prime + 2Q - c", -2 * a + 2 * risk(F("1.10")) - F(".62"), ">", 0)
    test(
        "cosine test at 1.50",
        c1 * (F(".352") - 2 * a * F("1.50")) + 2 * s1 * (risk(F("1.50")) - F(".31")),
        "<",
        ".421747",
    )
    c0, c1, s0, s1 = trig(3, r)
    for R, b, m, lo, hi in [
        (".30", ".352", ".08", ".0550", "-.000757"),
        (".27", ".296", ".04", ".0135", "-.001063"),
    ]:
        b, m, k = F(b), F(m), F("1.031") / 3
        assert b - m * r > 0 and k > F(R) and c0 > 0
        test(f"T'(0.59), R={R}", (b - m * r) * c0 - (m + 3 * k - 3 * F(R)) * s1, ">", lo)
        test(f"T(0.59), R={R}", F(".17") - k + (b - m * r) * s1 + (k - F(R)) * c1, "<", hi)
    test("short action slope intercept, R=.27", a * F("7.70") - F(".10") / F("7.70"), "<", ".296")
    test("log(9/4)", ball("9/4").log(), "<", ".811")
    t0 = F("4.03") * 3 / 4
    test("distant action threshold t0", t0, "==", "3.0225")
    test("weighted risk intercept", F(".17") * (1 + F(9, 4)), "==", ".5525")
    h = (t0**2 - F("1.80") ** 2) / (F(97, 30) ** 2 - F("1.80") ** 2)
    lower = ball(t0) * ball(-F(".365") * (1 - h) - h / 16 - t0**2 / 8).exp()
    test("interpolated B_1(t0)", lower, ">", ".857")
    # The B_1(1.50) lower endpoint comes from S1.1.
    for x, base_bound, bound in [(F("1.50"), ".6963", ".9908"), (t0, ".857", "1.253")]:
        tag = "1.50" if x < 2 else "t0"
        test(
            "weighted cost at " + tag,
            ball(base_bound) * 3 / 2 * ball(-(F(".811") ** 2) / (2 * (x * x + 4))).exp(),
            ">",
            bound,
        )
        test("competing risk sum at " + tag, F(".5525") + a * x * (F("8.80") - x), "<", bound)

    # S4.2. Bound the full intervals by chords, then maximize each
    # chord minus 1.25 d^2 over the entire real line.
    sec = "S4.2"

    def D(x):
        return x + 2 * x / (x * x + F("0.25"))

    def mills_lower(x):
        return x * (x * x + 5) / (x**4 + 6 * x * x + 3)

    def mills_upper(x):
        return (x * x + 2) / (x * (x * x + 3))

    W = F("1.17")
    test("width before separation", F(".133") * F("8.76"), "<", "1.17")
    rows = [
        (
            "3.60",
            ".0304",
            [
                ("0", "2.81", ".00775", ".026"),
                (".19", "2.56", ".0154", ".054"),
                (".38", "2.3", ".03", ".11"),
                ("1.17", ".4", "10/27", "1.37"),
            ],
        ),
        ("4.75", ".0014", [("0", "4", ".00016", ".001"), ("1.17", "2.8", ".008", ".05")]),
    ]
    for gap, chord_bound, points in rows:
        delta = F(gap)
        chords = []
        prev = None
        for ds, bs, density, upper in points:
            d, b, f = F(ds), F(bs), F(density)
            tag = f"Delta={gap}, d={ds}"
            test(
                "threshold minus D(b), " + tag,
                delta - d - W**2 / (4 * (delta + d)) - D(b),
                ">=",
                0,
            )
            approx = F(".4") / series(b * b / 2, 11)
            if density == "10/27":
                test("1.08 phi(b), " + tag, F("1.08") * approx, "<", ".4")
            else:
                test("phi(b), " + tag, approx, "<", density)
            # Both affine upper bounds increase in f. For the Mills
            # bound this uses 1.8*(b^2+1)*(b^2+1/4)-b^2*(b^2+9/4)>0.
            assert b * b + F("4.25") - b * D(b) > F("2.25") and D(b) * b / (1 + b * b) < F("1.8")
            tail = max(F(".5") - F(".4") * b, b * f / (1 + b * b))
            cap = (delta + d) * ((b * b + F("4.25") - b * D(b)) * f - F("1.25") * D(b) * tail)
            test("gap integral, " + tag, cap, "<", upper)
            if prev is not None:
                x, y = prev
                slope = (F(upper) - y) / (d - x)
                chords.append(y - x * slope + slope**2 / 5)
            prev = (d, F(upper))
        assert prev[0] == W and F(points[0][0]) == 0
        test("maximum chord cost, Delta=" + gap, max(chords), "<", chord_bound)
    test("D(6)", D(F(6)), "<", "7.20")
    test("degree 11 lower sum for exp(3.92)", series(F("3.92"), 11), ">", 50)
    # Integrate z^4 against phi twice by parts.
    tails = 2 * (6**3 + 3 * 6 + 3 * mills_upper(F(6)))
    test("two tails", ball(tails) * ball(".399") * A(-18).exp(), "<", ".0001")
    test("total two-gap loss", F(".0304") + F(".0014") + F(".0001"), "<", ".032")
    density0 = 1 / (2 * A.pi()).sqrt()
    test("phi(0) lower", density0, ">", ".3989")
    test("phi(0) upper", density0, "<", ".3990")
    for rs in (".06", ".133"):
        R = ball(rs)
        test(
            "first slope test at r=" + rs,
            ball(".08") / R + 2 * ((1 + ball("8.76") ** 2 * R * R).sqrt() - 1) + ball(".375"),
            "<",
            "2.0473",
        )
    test(
        "conditional variance at R=8.76",
        F("4.38") ** 2 / (3 + 2 * F("4.38") ** 2 / 125),
        "<",
        "5.81",
    )
    test(
        "posterior variance coefficient",
        ball("5.81") * 4 * ball((F(".06") * F("8.76")) ** 2).exp(),
        "<",
        32,
    )
    for ps in ("0", ".17"):
        P0 = F(ps)
        for name, R in [("0.06", F(".06")), ("boundary", F(".041") + F(".033") * P0)]:
            test(
                f"second slope test at P={ps}, {name}",
                F(".08") / R + 32 * R**2 + R + F("1.25") * P0,
                "<",
                "2.047",
            )

    d, r, w, b = map(F, ("8.20", "4.40", "4.311", "3.80"))
    kappa = 15 * d / 64 - 1 / d
    test("old threshold", ball(".96").sqrt() * ball(r), ">", "4.311")
    test("prefix exponent", F("4.75") * kappa * 8 / 3, ">", 22)
    test("branch exponent", F(".133") * kappa * 8 / 3, "<", ".64")
    test("maximum of v-v^3", 2 / (3 * A(3).sqrt()), "<", ".4")
    test("trigonometric factor", (2 * A.pi() / (2 + A(2).sqrt())).sqrt(), "<", "1.357")
    test(
        "interaction coefficient",
        ball("1.357") * ball(d) * ball(-15 * d * d / 128).exp(),
        "<",
        ".004211",
    )
    for ys, mid, end, cap, decay, upper, lower in [
        ("7.50", 14, 102, 320, ".129", ".037", ".050"),
        ("25.22", 6880, 126, 9850, ".0061", ".1325", ".1326"),
    ]:
        tag = ", y=" + ys
        y = F(ys)
        x, u = (y + r) / 5, (y - F("4.35")) / 5
        m = 3 / x + 2 * x / (x * x + 5)
        test("hazard" + tag, x / 5 + m / 25, "<", "1.22")
        test("x^2/2-22" + tag, x * x / 2 - 22, "<", -4)
        test(
            "earlier mass ratio" + tag, 5 * ball(x * x / 2 - 22).exp() / ball(".3989"), "<", ".25"
        )
        test("first exponential" + tag, ball((x * x - u * u) / 2).exp(), "<", mid)
        test(
            "second exponential" + tag,
            ball(r * r / 50 + r * max(F(".96"), y / 25)).exp(),
            "<",
            end,
        )
        T = F("1.22") * (F(".25") + 5 * mills_upper(u) * mid + F("1.76") * end)
        test("T(y)" + tag, T, "<", cap)
        test("interaction" + tag, ball(".004211") * A(cap) ** (A(3) / 8), "<", upper)
        test("exp(-xw/5)" + tag, ball(-x * w / 5).exp(), "<", decay)
        test(
            "cost reduction" + tag,
            a * ((w - b) * (w + b - 2 * m) - 50 * F(decay) / x**2),
            ">",
            lower,
        )

    # S4.3. The first mass bound uses a state-dependent T, the
    # second the constant A0. Both use the same three vertex tests.
    sec = "S4.3"

    def cubic(x):
        return 16 * x**3 - 112 * x * x + 236 * x - 84

    assert cubic(t).derivative() + t * cubic(t) == 115 + (4 * t * t - 14 * t + 11) ** 2
    for us, vs, ml, k, eu, ev, cost in [
        ("5/8", "2", "2.418", "4.29", "1.215", "7.390", "18.27"),
        ("7/4", "8/3", "3", "7.90", "4.623", "35.008", "62.34"),
    ]:
        u, v = F(us), F(vs)
        tag = f", (u,v)=({us},{vs})"
        test("exp(u^2/2)" + tag, ball(u * u / 2).exp(), ">", eu)
        test("exp(v^2/2)" + tag, ball(v * v / 2).exp(), "<", ev)
        test("v+M(v)" + tag, v + mills_lower(v), ">", ml)
        assert cubic(v) > 0 and cubic(u) > 0
        upper = (cubic(v) * F(ev) - cubic(u) * F(eu)) / 115 + mills_upper(v) * F(ev)
        test("norm squared" + tag, upper / F(".3989"), "<", cost)
        test("K^2" + tag, F(k) ** 2, ">", cost)
    pairs = [(F(x), F(y)) for x, y in [(".44", "1.41"), (".176", "1.92"), ("2.73", ".093")]]
    for j, (x, y) in enumerate(pairs, 1):
        test(f"P4 product, pair {j}", (series(x, 4) - 1) * (series(y, 4) - 1), ">", "1.06")

    rmin, rmax = F("2.20"), F("4.40")
    for ys, cs, es, ss, ls, ds, c1, lower, Tmax, u1, u2, b1, e1, b2, e2 in [
        (
            "7.50",
            "2.70",
            ".11",
            ".098",
            "2.58",
            "4.04",
            "1.50",
            "4.45",
            "4.04",
            "4.28",
            "4.40",
            ".8328",
            "2.30",
            ".6832",
            "2",
        ),
        (
            "10.90",
            "2.08",
            ".17",
            ".133",
            "2.43",
            "4.19",
            "1",
            "3.67",
            "4.18",
            "3.61",
            "2.58",
            ".8744",
            "2.40",
            ".384",
            "1.5",
        ),
    ]:
        y, c, e, slope, ell, bound = map(F, (ys, cs, es, ss, ls, ds))
        tag = ", y0=" + ys
        test("earlier displacement" + tag, t0 - slope * rmax, ">", ls)
        test("outgoing gap" + tag, bound - slope * rmax, ">", "3.60")
        for step, trial in enumerate(
            [
                (ss, ls, ds, c1, "5/8", "2.418", "4.18"),
                (".047", "3.82", "5.10", "2.20", "7/4", "3", "3.64"),
            ],
            1,
        ):
            slope, ell, bound, bias, u, m, cap = map(F, trial)
            for j, (b, h) in enumerate(((ell, F(0)), (bound, F(0)), (bound + slope * c, c)), 1):
                a1 = (m - u) * b - cap
                a2 = m * b - b * b / 2 - bias + h / 6
                # The best of the three lower pairs must lie below
                # both exponents at this vertex.
                slack = max(min(a1 - x, a2 - y0) for x, y0 in pairs)
                test(f"pass {step}, vertex {j}, paired slack" + tag, slack, ">=", 0)
        left = (
            c + rmin + (y / 25 - F(1, 6)) * c * c / 2 - y * rmin**2 / 50 - (c**3 + rmin**3) / 150
        )
        test("earlier mass lower bound" + tag, left, ">", lower)
        T1 = ball("4.29") * ball(e + a * rmin * rmin).sqrt()
        T2 = ball("4.29") * ball(e + a * rmax * rmax).sqrt()
        test("T(r_max)" + tag, T2, "<", Tmax)
        test("chord slope" + tag, (T2 - T1) / ball(rmax - rmin), ">", ".70")
        test("hazard at r_max" + tag, (y + rmax) / 25 + 1 / (y + rmax), "<", ".70")
        for step, (r, cap, bias, upper, bexp, emax) in enumerate(
            [(rmax, Tmax, c1, u1, b1, e1), (rmin, "3.64", "2.20", u2, b2, e2)], 1
        ):
            exponent = F(cap) - F(bias) - r * (2 * y + r) / 50
            test(f"pass {step}, exponent" + tag, exponent, "<=", bexp)
            test(f"pass {step}, exponential" + tag, ball(bexp).exp(), "<", emax)
            test(
                f"pass {step}, later mass" + tag,
                5 * F(emax) * mills_upper((y + r) / 5),
                "<",
                upper,
            )
            assert F(upper) < F(lower)
    test("branch slope at e0=.17", F(".041") + F(".033") * F(".17"), "<", ".047")
    test("second pass displacement", F("4.03") - F(".047") * rmax, ">", "3.82")
    test("necessary e(s)", (F("3.64") / F("7.90")) ** 2, ">", ".212")
    test("upper slope for distant action", a * F("5.10") - F(".042") / F("5.10"), "<", ".196")
    test(
        "squared slope lower minus upper",
        F(".042") * (F("2.062") - 3 * F(".382")) - F(".196") ** 2,
        ">",
        0,
    )
    test("jump after continuation", F("5.10") - F(".047") * rmax, ">", "4.88")

    # S4.4. Integrate the polynomial majorants and minorants exactly.
    sec = "S4.4"

    def integral(poly, low, high):
        prim = poly.integral()
        return prim(q(high)) - prim(q(low))

    test("starting point at limiting center", F("7.50") - F("4.35"), "==", "3.15")
    test("maximum exterior length", F("4.35") + rmax, "==", "8.75")
    test("translated right endpoint", F("3.15") + F("8.75"), "==", "11.90")
    u = -q(".30") * t - t * t / 50
    test("maximum u on both intervals", u(q("-4.35")), "<", 1)
    test("positive Taylor tail multiplier", F(8, 7), "<", 2)
    for name, low, weight, start, den, ratio, target in [
        ("variance", "-4.35", (t + q("1.5")) ** 2, "-4.35", "9.87", "4.451", "4.78"),
        ("mean positive part", "-2.08", t, "0", "5.03", ".724", ".73"),
    ]:
        denominator = integral(series(u, 7), low, "4.40")
        numerator = integral((series(u, 6) + q("1/2520")) * weight, start, "4.40")
        test(name + ", denominator", denominator, ">", den)
        test(name + ", ratio", numerator / denominator, "<", ratio)
        test(name + ", upper bound", F(ratio), "<", target)

    # Transfer these two bounds to the exterior and central groups in D.6.
    for c, radius, cap in [(".30", "4.19", "2.53"), ("1.01", "4.35", "3.42")]:
        C, R = ball(c), ball(radius)
        test(f"M_{c}({radius})", R / (1 - (-C * R).exp()) - 1 / C, "<", cap)
    # Switch radii come from the increasing functions ell_P(d) and d-ell_P(d).
    for lo, hi, small, large in [
        ("5.10", "8.06", "2.08", "4.35"),
        ("5.70", "7.70", "2.38", "4.19"),
    ]:
        left, right = ball(lo), ball(hi)
        test(
            "minimum radius at d=" + lo,
            (600 * left**2 - 625 * ball(".17")).sqrt() - 24 * left,
            ">",
            small,
        )
        test(
            "maximum radius at d=" + hi,
            25 * right - (600 * right**2 - 625 * ball(".17")).sqrt(),
            "<",
            large,
        )
    for ps, lower in [(".11", "2.70"), (".17", "2.54")]:
        d0 = ball("6.02")
        test(
            "radius at d=6.02, P=" + ps,
            (600 * d0 * d0 - 625 * ball(ps)).sqrt() - 24 * d0,
            ">",
            lower,
        )
    test("central state variance", F("4.19") ** 2 / (3 + 2 * F("4.19") ** 2 / 125), "<", "5.36")
    test("central action width", F(".04463") * F("8.38"), "<", ".375")
    test("central action variance", F(".04463") ** 2 * F("5.36"), "<", ".0107")
    test("central mean displacement", F(".04463") * F("2.53"), "<", ".114")
    test("exterior negative mean displacement", F(".04661") * F("3.42"), "<", ".160")
    test("exterior positive mean displacement", F(".04661") * F(".73"), "<", ".035")
    test("exterior action displacement", F(".047") * F("7.82"), "<", ".374")
    test("exterior action variance", F(".047") ** 2 * F("4.78"), "<", ".0107")
    test("largest possible new center", 17 + F(".160") + F("8.06"), "==", "25.22")
    test("mean after two additions", F("7.50") + 2 * F("5.10") - F(".160"), ">", 17)
    test("appended mean spacing lower", F("5.10") - F(".195"), ">", "4.90")
    test("appended mean spacing upper", F("8.06") + F(".195"), "<", "8.26")
    # (D.8). A discarded state with h <= 8.06 - rmax contradicts the two cost bounds.
    h0 = F("8.06") - rmax
    test("stopping estimate, margin at h=3.66", F(".96") * rmax**2 - F("4.25") - h0**2, "==", "0.94")
    # h + sqrt(.96) * (8.06 - h)_+ increases, and z - y < .035.
    test("stopping estimate", ball(h0 - F(".035")) + ball(".96").sqrt() * ball(rmax), ">", "7.93")


def check_spacing():
    """S5.1 up to the contradiction between the two bounds for D."""

    def test(label, value, relation, target):
        report("S5.1", label, value, relation, target)

    # Entry to the first-violation argument in Corollary E.1.
    start = F("6.156") - F(".16") - max(F(".16"), F("7.50") / 76 + F(".045") * F("2.095"))
    test("central mean gap, lower bound", start, ">", "5.80")
    for ds, u in [("5.80", "3.34"), ("8.26", "4.57"), ("6.40", "3.64"), ("6.40", "3.575")]:
        d, r = F(ds), F(u)
        test(
            f"opposite-center test at d={ds}, u={u}",
            F(".0384") * r * r - F(".17") - F(".04") * (d - r) ** 2,
            ">",
            0,
        )

    def J(x):
        return A(".93") * x + A("2.46")

    def tail(x, upper):
        x = A(x)
        density = (-x * x / 50).exp() / (50 * A.pi()).sqrt()
        return 25 * density / (J(x) if upper else x + 25 / x)

    test(
        "affine hazard, discriminant margin",
        100 * F(".93") ** 2 * F(".07") - F("2.46") ** 2,
        ">",
        0,
    )
    # Tilt both intervals to the largest q. Omitting the upper limit in
    # the numerator enlarges the mass ratio.
    odds = tail("12.60", True) / (tail("20.80", False) - tail("24.80", True))
    test("upper log mass ratio", odds.log(), "<", 6)

    a, v = A(".375"), A(".011")
    for s, N in [("4.88", 1000), ("3.80", 1)]:
        for ds in ["4.90", "6.40"]:
            d = A(ds)
            ratio = 1 + v * ((a * d / 2).exp() - 1 - a * d / 2) / a**2 + N * (-A(s) * d / 2).exp()
            test(f"likelihood upper bound at s={s}, d={ds}", ratio, "<", "1.09")
    test("minimum length q-p", F("2.30") + F("2.20") - F(".035"), ">", "4.25")
    test("mass m, lower bound", tail("15.10", False) - tail("18.90", True), ">", ".001")
    test(
        "twice the remaining tail fraction at q=9.70",
        2 * tail("13.70", True) / tail("9.70", False),
        "<",
        1,
    )
    test("absolute t+L at u=0, upper bound", A("1.09").log() + v / 2, "<", ".1")
    # The bound on |u| decreases. Adding d/2 gives a convex function of d.
    min_d = F("4.90")
    max_u = F("10.1") / (min_d - F(".75"))
    test("minimum d/2 minus upper bound on |u|", min_d / 2 - max_u, ">", 0)
    for ds in ["4.90", "6.40"]:
        d = F(ds)
        test(f"maximum observation distance at d={ds}", F("10.1") / (d - F(".75")) + d / 2, "<", 5)
    test("upper bound on |u|+|tau|", max_u + 10 / min_d, "<", "4.90")

    def shift(x):
        return v * (v / 2).exp() * (((a * x).exp() - 1) / a + a / 2)

    test("J_sh(5) + J_sh(1.4)", shift(A(5)) + shift(A("1.4")), "<", ".19")

    pi = A.pi()

    def kernel(d):
        return pi / 8 - (4 - pi) / (2 * d * d) - 4 * A(-6).exp() / 3

    def force(d, L):
        scale = (-d * d / 8 + L / 2).exp() / (2 * pi).sqrt()
        main = (d - A(".19")) ** 2 * (-v / 2 - L * L / (2 * d * d)).exp() * kernel(d)
        return scale * (main - A("1.09") * pi)

    # For the logarithm of the leading coefficient the Hessian determinant
    # times d^6 is 2d^4/(d-.19)^2 - L^2, bounded below by 2d^2 - L^2.
    test("log concavity, scaled Hessian determinant lower bound", 2 * min_d**2 - 6**2, ">", 0)
    test("positive K^3 factor at smallest d", kernel(A("4.90")), ">", 0)
    j = A("2.16")
    test(
        "tail displacement beyond the switch",
        ((j + A(".035")) ** 2 + A("4.25")).sqrt() - j,
        "<",
        ".86",
    )
    test(
        "tail numerator increases in h", 1 - 25 / (F("9.70") + F("1.90") + F("2.16")) ** 2, ">", 0
    )
    test(
        "separate convexity, minimum J(q+w)^2 - 25(0.93)",
        J(A("13.76")) ** 2 - 25 * A(".93"),
        ">",
        0,
    )
    for qs in ["9.70", "14.79"]:
        q = A(qs)
        B = A("8.79") + 25 / (q + A("5.77"))
        for hs in ["1.90", "3.61"]:
            h = A(hs)
            w = h + j
            U = (h + A(".07") * q - A("2.46") + B / ((w * J(q + w / 2) / 25).exp() - 1)) / 25
            test(f"U({qs},{hs})", U, "<", ".0926")

    test("M_q, lower bound", F("4.25") * F(".93") / 25, ">", ".155")
    for qs, length, bound in [
        ("9.70", "4.25", "1.39"),
        ("12.19", "4.49", "1.97"),
        ("14.79", "5.09", "2.755"),
    ]:
        q, width = A(qs), A(length)
        M = ((width * J(q - width / 2) / 25).exp() - 1).log()
        test(f"M({qs},{length})", M, ">", bound)
    upper = (1 + A("-1.97").exp()) * (J(A("14.79")) + A(".93") * A("5.09") / A(".15")) / 25
    test("derivative of M(Q,v) along spacing boundary", upper, "<", "2.275")

    # On the upper band log F minus 0.20 (L-L_lower) is concave, so the
    # four corners suffice. On the lower band use concavity at fixed L.
    for ds, base, top in [
        ("4.90", ".17", ".17"),
        ("5.80", ".0957", ".41"),
        ("6.40", ".09284", ".28"),
    ]:
        d = A(ds)
        ell = A("1.39") if F(ds) <= F("5.80") else A("1.39") + A("2.275") * (d - A("5.80"))
        for label, L, limit in [("L_lower", ell, base), ("6", A(6), top)]:
            result = force(d, L)
            test(f"F({ds},{label})", result, ">", limit)
            if ds != "4.90":
                test(
                    f"F({ds},{label}) exp(-0.20(L-L_lower))",
                    result * ((ell - L) / 5).exp(),
                    ">",
                    ".0928",
                )
    test("slope of F lower bound in r", F(".0928") * F(".20") * F(".155"), ">", ".0028")
    test("F-U margin at r=0 on upper band", F(".0928") - F(".0926"), ">", 0)
    test("U upper bound for r <= 6.01", F(".0926") + F(".0028") * F("6.01"), "<", ".17")


def check_refit():
    """Independent exact arithmetic for the six diagonal and six crossed refit tests."""
    from fractions import Fraction
    from math import comb, factorial
    from flint import fmpq_poly as P, fmpq as Q
    from itertools import combinations_with_replacement

    def F(t):
        a = Fraction(str(t))
        return Q(a.numerator, a.denominator)

    def frac(t):
        return Fraction(int(t.p), int(t.q))

    X = P([0, 1])

    def parts(v):
        w = P([0])
        for j in range(v.degree(), 0, -1):
            z = v[j] * X ** (j - 1)
            v += z.derivative() - X * z
            w += z
        assert v.degree() <= 0
        return v[0], w

    def exp(n):
        return sum(X ** (2 * i) / (2**i * factorial(i)) for i in range(n + 1))

    def test():
        mu, W = parts((X - 1) ** 16)
        assert mu > 0
        a = F(".267")
        h2 = (X * X - 1) / 2
        h3 = (X**3 - 3 * X) / 6
        h4 = (X**4 - 6 * X**2 + 3) / 24
        polys = [h2 + t * h3 + v * h4 for t, v in [(-a, a * a), (0, -a * a), (a, a * a)]]
        lo = F("1e3")
        for p in polys:
            dp = p.derivative()
            ev, q = parts(dp**2)
            for d, V in [(5.8, 1.119), (7.34, 1.178)]:
                d, V = F(d), F(V)
                assert ev < V
                H = (d - X) * p * p / 2 - p * dp - q
                v = (V - ev) * exp(8) - F(".4") * (H + ev * W / mu)
                assert v.degree() == 16
                for s in [F("-2.3"), F("2.65")]:
                    b = [v[i] * s**i / comb(16, i) for i in range(17)]
                    for x in [b, b[::-1]]:
                        for i in range(17):
                            y = sum(comb(i, j) * x[j] for j in range(i + 1))
                            lo = min(lo, y)
                            assert y > F(".004")
        report(
            "S5.1",
            "least adjacent sum across the six diagonal polynomials",
            frac(lo),
            ">",
            "0.004",
        )
        m2 = Q(59, 48) * (h2 * h2 + 6 * (a * h3) ** 2 + 16 * (a * a * h4) ** 2)
        v = F(".7") * exp(4) - m2 - (F(".8") * X**2 - F(".14") * X**4 + F(".0016") * X**8)
        assert all(z >= 0 for z in v.coeffs())
        report(
            "S5.1", "minimum coefficient after the M2 subtraction", frac(min(v.coeffs())), ">=", 0
        )

        # Treat u as the polynomial variable and evaluate derivative i in d using
        # the 11-point Newton interpolation formula, with a separate identity check.
        def cross(d, p, g):
            def one(x, p):
                return (
                    d * p.derivative()(x)
                    - p.derivative().derivative()(x)
                    - (1 + x * (d - x)) * p(x) / 2
                )

            x, y = d / 2 + X, d / 2 - X
            return p(x) * one(y, g) + g(y) * one(x, p)

        bounds = list(map(F, [5, 55, 2, 1, ".03", ".001"]))
        maxima = [F(-(10**6))] * 6
        for p, g in combinations_with_replacement(polys, 2):
            vals = [cross(F("5.8") + i, p, g) for i in range(11)]
            nxt = P([1])
            coeff = [P([0]) for _ in range(11)]
            for j in range(11):
                for i in range(j + 1):
                    coeff[i] += vals[0] * nxt[i] * factorial(i)
                vals = [v - u for u, v in zip(vals, vals[1:])]
                nxt = nxt * (X - j) / (j + 1)
            assert sum(t * (-1) ** i / factorial(i) for i, t in enumerate(coeff)) == cross(
                F("4.8"), p, g
            )
            for t in coeff:
                for i, b in enumerate(bounds):
                    v = t[2 * i] + (abs(t[2 * i + 1]) + (abs(t[2 * i - 1]) if i else 0)) / 2
                    assert v <= b
                    maxima[i] = max(maxima[i], v)
        for j, (a, b) in enumerate(zip(maxima, ("5", "55", "2", "1", "0.03", "0.001"))):
            report("S5.1", f"cross-term maximum for u^{2 * j}", frac(a), "<=", b)
        for d, b in [("5.8", "0.084"), ("7.34", "0.025")]:
            x = A(d)
            value = 52 * (A.pi() / 8).sqrt() * (x - A("5.8") - x * x / 8).exp() / x
            report("S5.1", f"cross-term F({d})", value, "<", b)

    test()


def check_risk():
    """Optional independent expansion of hand arithmetic in Appendix E.3."""
    from fractions import Fraction
    from itertools import accumulate

    def q(x):
        return Fraction(str(x))

    class Poly(dict):
        def __add__(p, r):
            p = Poly(p)
            for i, c in polynomial(r).items():
                p[i] = p.get(i, 0) + c
            return p

        __radd__ = __add__

        def __neg__(p):
            return p * (-1)

        def __sub__(p, r):
            return p + (-r)

        def __rsub__(p, r):
            return r + (-p)

        def __mul__(p, r):
            out = Poly()
            for (i, j), x in p.items():
                for (k, l), y in polynomial(r).items():
                    out[i + k, j + l] = out.get((i + k, j + l), 0) + x * y
            return out

        __rmul__ = __mul__

        def __truediv__(p, r):
            return p * (1 / q(r))

        def __pow__(p, n):
            return polynomial(1) if n == 0 else p * p ** (n - 1)

    def polynomial(r):
        return r if isinstance(r, Poly) else Poly({(0, 0): q(r)})

    U, V = Poly({(1, 0): 1}), Poly({(0, 1): 1})

    def expansion(x, y, B, R=None):
        c = 2 - B
        f = [
            y,
            c * (-1) + y * x,
            (y * (x * x - B) - 2 * c * x) / 2,
            (y * (x**3 - 3 * B * x) - 3 * c * (x * x - B)) / 6,
            (y * (x**4 - 6 * B * x * x + 3 * B * B) - 4 * c * (x**3 - 3 * B * x)) / 24,
        ]
        h = q(".39")
        if R is None:
            R = (f[2] - q(".936") * f[3] - q(".468") * B * B + q(".125")) / q(".855")
        # Cross-multiply derivative of Q/f, using Taylor polynomial P rather than the displayed T
        p = f[0] + h * f[1] + h**2 * f[2] + h**3 * f[3] - h**4 * R
        z = f[1] + 2 * h * f[2] + 3 * h**2 * f[3] - 4 * h**3 * R
        out = (((y - c * h) * (x - B * h) - c) * p - (y - c * h) * z) / (h**3)
        t = (
            R * ((y - c * h) * (4 - x * h + B * h * h) + c * h)
            + 4 * y * f[4]
            - c * h * (x * f[3] - B * f[2])
            - B * h * (y - c * h) * f[3]
        )
        assert not any((out - t).values())
        return out

    for b in [0, 1]:
        first = expansion(q("2.12") + 3 * V, q("2.12") + U, b)
        base = q(".09") + 9 * U + q("3.6") * V - 19 * V**2 + q("2.35") * V**3 + 54 * V**4
        assert min((first - base).values()) >= 0
        report(
            "S5.2",
            f"first allowance, least coefficient after subtraction (B={b})",
            min((first - base).values()),
            ">=",
            0,
        )
        for a0, w, k in [[2.9, 0.78, 0.85], [3.2, 1.055, 0.33]]:
            a0, w, k = map(q, [a0, w, k])
            least = q(1000)
            for r, T in [(q(1) / 3, [0, w]), (q("2.65") - a0, [-w, 0])]:
                for s in T:
                    v = r + (s - r) * V
                    K = k * (1 + a0 * U) * (1 + (a0 * v) ** 2 / 2 + (a0 * v) ** 4 / 24)
                    p = expansion(a0 + U + v, a0 + U - v, b, K)
                    assert max(max(i, j) for (i, j), c in p.items() if c) <= 6
                    values = [
                        min(accumulate(p.get((i, j), 0) for j in range(7))) for i in range(7)
                    ]
                    assert min(values) > q(".16")
                    least = min(least, min(values))
            report("S5.2", f"minimum partial sum, a0={a0}, B={b}", least, ">", "0.16")

    def phi(x):
        return (-x * x / 2).exp() / (2 * A.pi()).sqrt()

    for a0, k, b, logcap in [("2.9", "0.85", "0.008", "4.5"), ("3.2", "0.33", "0.00125", "6.75")]:
        a = A(a0)
        report("S5.2", f"kappa_0 pi phi(a_0), a_0={a0}", A(k) * A.pi() * phi(a), "<", str(2 * q(b)))
        report(
            "S5.2",
            f"lower bound on 0.03/C, a0={a0}",
            A(".03") / (A.pi() * phi(a) * (A(logcap) / 2).exp()),
            ">",
            "0.125",
        )
    report(
        "S5.2",
        "negative log ratio, bound on -CD",
        11 * A.pi() * phi(A("3.9")) * A("2.375").exp() / A("3.9"),
        "<",
        "0.03",
    )
    for a, m, p in [("2.9", "1.83", "-0.57"), ("3.6", "2.47", "0.60")]:
        x = A(a)
        v = (1 / x - A(p) / A(m)).max(0)
        report(
            "S5.2",
            f"positive log ratio, bound from a={a}",
            5 * A.pi() * phi(x) * (-x * v).exp() * (A(p) + A(m) * v),
            "<",
            "0.03",
        )
    report("S5.2", "positive-t quotient", (1 - A("-0.75075").exp()) / A(".39"), ">", "1.3")
    report(
        "S5.2",
        "T polynomial at u=0.425",
        q("3.6") - 19 * q(".425") + q("2.35") * q(".425") ** 2 + 54 * q(".425") ** 3,
        ">",
        0,
    )


def check_s534():
    """Analytic endpoint reductions in S5.3 and S5.4. All normals use Arb erfc."""
    pi = A.pi()

    def dec(s):
        return [A(x) for x in s.split()]

    def compare(label, val, sign, target):
        report(section, label, val, sign, target)

    def lt(label, val, target):
        compare(label, val, "<", target)

    def gt(label, val, target):
        compare(label, val, ">", target)

    def bounds(label, lo, hi, left, right):
        gt(label + " lower", lo, left)
        lt(label + " upper", hi, right)

    def phi(x):
        return (-(A(x) ** 2) / 2).exp() / (2 * pi).sqrt()

    def g(x):
        return phi(A(x) / 5) / 5

    def G(x):
        return (A(x) / (5 * A(2).sqrt())).erfc() / 2

    def hazard(x):
        return g(x) / G(x)

    def hazard1(x):
        return hazard(x) * (hazard(x) - A(x) / 25)

    def moments(x):
        # Centered at the lower limit.
        tail = G(x)
        m1 = 25 * g(x) - x * tail
        return tail, m1, 25 * tail - x * m1

    def variance(p, w):
        q = p + w
        m = G(p) - G(q)
        return 25 + 25 * (p * g(p) - q * g(q)) / m - (25 * (g(p) - g(q)) / m) ** 2

    def mean0(w):
        return 25 * (g(0) - g(w)) / (G(0) - G(w))

    def R(z):
        return A("2.244") + (1 + ((z + A("6.8")) / A("21.2")) ** 2).sqrt()

    def Rp(z):
        return (z + A("6.8")) / A("21.2") ** 2 / (R(z) - A("2.244"))

    def Rpp(z):
        return 1 / (A("21.2") ** 2 * (R(z) - A("2.244")) ** 3)

    def W(z):
        return R(z) + R(-z)

    def N(z):
        # Positive solution of y - R(-y) = z + R(z).
        a = z + R(z) + A("2.244")
        v = a - A("6.8")
        return a + (v + A("21.2") * (A("21.2") ** 2 - 1 + v * v).sqrt()) / (A("21.2") ** 2 - 1)

    def derivatives(z):
        y = N(z)
        yp = (1 + Rp(z)) / (1 + Rp(-y))
        return yp - 1, (Rpp(z) + Rpp(-y) * yp**2) / (1 + Rp(-y))

    section = "S5.3"
    gt("common width slope", 2 * mean0(A("6.488")) / 25, ".225")
    lt("log width coefficient", 4 / (A("21.2") * A("6.488")), ".03")
    for z, lim in [(26, 34), (34, 43), (43, 53)]:
        lt("N(%d)" % z, N(z), lim)
    lt("lower q domain end", 26 + R(26), "30.1")
    lt("upper q domain end", 43 + R(43), 48)
    gt("upper d domain start", N(26) - 26, "7.9")
    lt("spacing at -3.30", N(-A("3.30")) + A("3.30"), 10)
    for d, q in [(A("6.488"), A("30.1")), (A("7.9"), 48)]:
        dx = (1 + 1 / A("21.2")) * q / 25
        gt("nominal xy at q=" + ("30.1" if q < 31 else "48"), (d / 2) ** 2 - dx**2, "8.8")
        gt("component minimum at q=" + ("30.1" if q < 31 else "48"), d / 2 - dx, "1.9")
    gt(
        "positive quadratic factor, nonpositive u",
        1 - (A("2.52") / A("6.48")) ** 2 / (A("3.24") ** 2 - 4) + A(".60") / (A("3.35") ** 2 - 4),
        "1.05",
    )
    gt(
        "positive quadratic factor, positive u",
        1
        - A(".116") / A("3.24")
        - A(".116") ** 2 / A("6.49")
        + A(".74") * (1 - 3 * A(".116") / A("3.24")) / (A("3.27") ** 2 - 4),
        "1.05",
    )
    lt("width through 6", W(6), "6.66")
    lt("right switch at 6", 6 + R(6), "9.42")
    lt("left switch at 6", 6 - R(-6), "2.76")
    gt("left switch at 3.30", A("3.30") - R(-A("3.30")), 0)
    lt("joint width exponent through 3.30", W(A("3.30")) ** 2 / 25, "1.75")
    lt("outgoing spacing through 3.30", max(N(0), N(A("3.30")) - A("3.30")), "6.62")
    lt("outgoing spacing through 6", N(6) - 6, "6.70")
    gt("mean B for nonpositive u", 1 - (A("2.52") ** 2 + A("10.2")) / A("6.48") ** 2, ".60")
    gt("mean B for positive u", 1 - (A(".75") ** 2 + A("10.2")) / A("6.48") ** 2, ".74")
    gt(
        "log slope at u=7",
        A(".5")
        - 7 / A("6.48") ** 2
        - 2 / (A("6.48") ** 2 - 14)
        - 14 / (A("6.48") ** 2 * (A("3.24") ** 2 - 4) - 49),
        0,
    )

    def astar(d):
        x = d / 2
        return pi * phi(x) * (-A("5.1") / A("6.48") ** 2).exp() * x * (x * x - 4) / 2

    def E(u):
        return (u / 2 - u * u / (2 * A("6.48") ** 2)).exp()

    gt(
        "sum of coefficients up to z star",
        A("2.10") * (astar(A("6.54")) * astar(A("6.62")) * E(-A("1.75"))).sqrt(),
        ".073",
    )
    gt(
        "sum of coefficients from z star to 6",
        A("1.05") * (astar(A("6.54")) + astar(A("6.70")) * E(-A("2.52"))),
        ".073",
    )
    for z, d in [(6, A("6.54")), (26, A("7.40"))]:
        u = A(".18") * (z - A("3.30"))
        gt("incoming odds excess at %d" % z, A(".19") * (z - R(-z)) - u, 0)
        lt("incoming spacing at %d" % z, N(-z) + z, ("6.54" if z == 6 else "7.40"))
        gt(
            "incoming coefficient at %d" % z,
            astar(d)
            * E(u)
            * (1 - 2 * u / A("6.48") ** 2)
            * (1 - u**2 / (A("6.48") ** 2 * (A("3.24") ** 2 - 4))),
            ".0712",
        )
    lt("predictor slope", A(".04") / A("1.1112"), ".036")
    bounds("half-width", W(0) / 2, W(26) / 2, "3.294", "3.84")
    bounds(
        "reference center shift ratio",
        A("6.8") / (A("21.2") ** 2 * (W(26) / 2 - A("2.244"))),
        A("6.8") / (A("21.2") ** 2 * (W(0) / 2 - A("2.244"))),
        ".009",
        ".015",
    )
    bounds("q intercept", W(0) ** 2 / 100, W(0) ** 2 / 100, ".434", ".435")
    lo = W(0) / 2 - A("2.244")
    hi = W(26) / 2 - A("2.244")
    bounds(
        "q slope in Z",
        (1 + 2 * A("2.244") / (lo + hi)) / (A("21.2") ** 2 + A("6.8") ** 2),
        (1 + A("2.244") / lo) / (A("21.2") ** 2),
        ".005",
        ".007",
    )
    lt("tilt T ceiling", (1 + A(".015")) ** 2 * A(".59") * 26**2 / 25, "16.5")
    compare("q polynomial maximum", 9 * (F(".095") * 4 / 3) ** 2 / 4, "==", ".0361")
    lt("centered variance", A("3.84") ** 2 / (3 + 2 * A("3.84") ** 2 / 125), "4.56")
    lt("state mean offset", A("3.84") * (1 / (A("4.1")).tanh() - 1 / A("4.1")), "2.91")
    for Z in (A(0), A(26) ** 2 / 25):
        gt(
            "lower offset test at Z=" + ("0" if Z < 1 else "27.04"),
            A("4.41") * (A(".434") + A(".005") * Z) - A("1.425") - A("1.031") * Z * A(".0361"),
            0,
        )
        gt(
            "upper offset test at Z=" + ("0" if Z < 1 else "27.04"),
            A(".149") * (3 + A(".434") * Z / (5 + A("16.5") / 7))
            - A("1.015") * (A(".435") + A(".007") * Z),
            0,
        )
    lt("predictor displacement", A(".036") * (A("4.81") + A("2.91")), ".278")
    lt("predictor second moment", A(".036") ** 2 * A("4.56"), ".00591")
    gt(
        "admissible square coefficient",
        A(".52") - A(".03") - A(".88") * (A(".01182") + 8 * A(".0107")),
        ".40",
    )
    for name, x, y, c in [
        ("right", A("4.81"), A(".14"), -A("1.90")),
        ("left inward", A("3.60"), -A(".08"), A("3.60")),
        ("left outward", A("4.81"), -A(".08"), A("1.90")),
    ]:
        z = min(A(26), max(A(0), -100 / c - x / y))
        lt(
            name + " strip",
            A(".036") ** 4 * (x + y * z) ** 4 * (c * z / 25).exp() / A("3.8"),
            ".00033",
        )
    lt(
        "variance on inward strip",
        A(".036") ** 4
        * A("4.56") ** 2
        * (26 * A("3.60") / 25 + (A("1.90") ** 2 - A("3.60") ** 2) / 50).exp()
        / A("3.8"),
        ".00033",
    )
    lt("combined strip error", 8 * A("1.76") * A(".00033"), ".005")

    section = "S5.4"

    def beta(z):
        return A(".277") + A(".0008") * z

    def H(z, r):
        return A("5.145") + A(".052") * z + beta(z) * r

    def L(h):
        u = h - A("6.55")
        return A("3.760") + A("3.215") * u + A(".55") * u * u

    bounds("early H", H(A("7.30"), A("2.16")), H(17, A("4.81")), "6.10", "7.43")
    lt("early maximum weight", A(".08") * (H(17, A("2.16")) - A(".03") - A("2.16")), ".38")
    bounds("early L domain", L(A("5.95")), L(A("7.45")), "2.028", "7.14")
    gt("L minimum derivative", A("3.215") - A("1.1") * A(".60"), "2.55")
    lt("early log interpolation", A(".55") * A(".375") ** 2 / 4, ".020")
    lt("binary tail probability at 1.90", G(A("9.5")), ".04")
    gt("log ratio threshold clearance", L(A("5.95")) - A(".375") * A("8.03") / 2, 0)
    lt("positive binary support endpoint", A("7.45") + A(".17") / A(".38"), "8.03")
    for corner, (t, l) in enumerate(
        [(A("3.8"), 5), (A("4.6"), 5), (A("4.6"), A("7.14")), (A("8.03"), A("7.14"))], 1
    ):
        loss = (
            A(".0107")
            * (A(".0107") / 2).exp()
            * (A(".375") / 2 + ((A(".375") * (t / 2 + l / t)).exp() - A(".96")) / A(".375"))
            / t
        )
        lt("binary loss corner " + str(corner), loss, ".021")
    for t in [A("3.8"), A("4.6")]:
        gt(
            "binary comparison L=5 at " + ("3.8" if t < 4 else "4.6"),
            A(".979") ** 2 * t * pi * phi(t / 2) * (A("2.5") - (25 + 32 / pi) / (2 * t * t)).exp(),
            2,
        )
    # Rebuild S1.1's test function at the seven supporting points.
    bvals = dec("5.48 5.94 6.38 6.81 7.22 6.50 7.38")
    floors = ".3506 .3186 .2958 .2781 .2697 .1598 .1411".split()
    for j, (b, sf) in enumerate(zip(bvals, floors)):
        if j < 5:
            h = A("5.95") + A(".375") * j
            logratio = L(h) - A(".020")
            tau, p, rate = A("3.425"), A(".17"), A(".38")
        else:
            logratio = A("3.20") + A("2.90") * (j - 5)
            h = A("7.70") + A(".27") * (logratio - A("4.90"))
            tau, p, rate = A(3), A(0), A(".21")
        t, D = logratio / 2, b / 2
        terms = [(A(".25"), 2), (A(1), 5)]
        integral = sum(
            c * ((-r * t * t / (2 + 2 * r * D * D)).exp()) / (1 + r * D * D).sqrt()
            for r, c in terms
        )
        ss = A(0)
        for r, c in terms:
            for v, k in terms:
                w = r + v
                alpha = 1 + w * D * D
                q0 = (D * D - w * t * t) / 2

                def psi(y):
                    return (q0 + y * y / (2 * alpha)).exp() / alpha.sqrt()

                ss += c * k * (psi((w * t - 1) * D) + (-logratio).exp() * psi((w * t + 1) * D))
        key = "support %d " % (j + 1)
        gt(key + "scaled cost", A(".979") ** 2 * b * b * integral**2 / ss, sf)

        def line(t):
            return p + rate * (h - t)

        F0 = A(sf)
        v = (
            (F0 * tau / (b * line(tau))).log()
            + (b * b - tau * tau) / 8
            - (11 + logratio**2) / 2 * (1 / tau**2 - 1 / b**2)
        )
        qp = 1 / b + rate / line(b) - b / 4
        qn = qp + (11 + logratio**2) / b**3
        qpp = -1 / b**2 + rate**2 / line(b) ** 2 - A(".25")
        gt(key + "q(tau)", v, ".25")
        lt(key + "left slope", qn, "-.005")
        gt(key + "right curvature", qpp, ".90")
        gt(key + "quadratic minimum", (F0 / line(b)).log() - qp**2 / (2 * qpp), ".0004")
    for j, r in enumerate([A("2.16"), A("4.81")]):
        z = A(17)
        q = z + r
        h = A("7.695") + A(".23") * (r - A("3.50"))
        logratio = A("4.90") + (h - A("7.70")) / A(".27")
        gt("late log ratio " + str(j), ((G(z - A("2.30")) - G(q)) / G(q)).log(), "3.2055")
        gt(
            "late mass excess " + str(j),
            ((G(z - A("3.18")) - G(q)) / G(q)).log() - logratio - A(".0055"),
            ".036",
        )
    gt("late reference log ratio", (G(17 - A("3.18")) / G(17 + A("2.16")) - 1).log(), "3.74")
    lt("late mass chord error", A("2.65") ** 2 / 200, ".036")
    lt("late transfer", A(".27") * A(".21") * (-(A("3.74") + A("3.20")) / 2).exp(), ".0018")
    # Apply the chord test first in the radius and then in the final mean.
    # C is linear in the radius, so subtracting b*C leaves F_rr unchanged.
    radii = dec("2.16 3.30 4 4.81")
    floors = ".017 .008 .007 .048".split()
    radius_limits = ".058 .102 .199".split()
    mass_rows = [(A("7.30"), 2), (A("11.70"), 4), (A(17), 4)]
    za = mass_rows[0][0]
    gt(
        "mass-ratio derivative lower bound",
        (A("2.16") + A("2.30")) / 2 - 2 * A("1.4") / (H(za, A("4.81")) - A(".03") - A("4.81")),
        0,
    )
    for i, (z, factor) in enumerate(mass_rows):
        for j, r in enumerate(radii):
            q = z + r
            h = H(z, r)
            s = z + h - A(".03")
            M = G(z - A("3.18")) - G(q)
            wt = A(".08") * (s * (G(q) - G(s)) - 25 * (g(q) - g(s)))
            ratio = (A(".38") * M / wt).log()
            if i == j == 0:
                m = G(z - A("2.30")) - G(q)
                gt("early log ratio", (A(".38") * m / wt).log(), "2.252")
                gt("early reference log ratio", ratio, "2.558")
                lt("early transfer", wt / (A("2.55") * (M * m).sqrt()), ".014")
            C = A(".0025") + A(".0057") * (r - radii[0]) / (radii[-1] - radii[0])
            margin = ratio - L(h) - A(".0055") - factor * C
            gt("mass row %d radius %d" % (i + 1, j + 1), margin, floors[j])
            if i == 0 and j > 0:
                bound = 1 / A(25) + 2 * ((1 - beta(z)) / (s - q)) ** 2 - A("1.1") * beta(z) ** 2
                lt("mass F_rr interval %d" % j, bound, radius_limits[j - 1])
                gt(
                    "radius chord clearance %d" % j,
                    A(floors[j - 1]).sqrt() + A(floors[j]).sqrt()
                    - (r - radii[j - 1]) * (A(radius_limits[j - 1]) / 2).sqrt(),
                    0,
                )
        if i:
            left, previous = mass_rows[i - 1]
            gt(
                "mean chord clearance %d" % i,
                A(previous).sqrt() + A(factor).sqrt() - (z - left) / A(2).sqrt(),
                0,
            )
    for r, cb in [(A("2.16"), ".0025"), (A("4.81"), ".0082")]:
        k = A(".052") + A(".0008") * r
        h = H(za, r) - A(".03") - r
        lt(
            "mass F_zz endpoint " + cb,
            (r + A("3.18")) ** 2 / 7500
            + 2 * k * k / (h * h)
            + (2 * k + k * k) / 75
            - A("1.1") * k * k,
            cb,
        )

    from types import SimpleNamespace

    def poly(d, s):
        a = d / 2
        x = a + s
        return ((a * a - 4) * x + a + 3 * s) / 2, ((a * a - 6) * x * x + 6 * x * s + 6) / 6

    for d, l, att, ca, cb in [
        (A("7.09"), A("4.32"), A(1), ".015", ".03"),
        (A("7.287"), A("5.064"), (-(A(".69") ** 2) / 2).exp(), ".0027", ".0038"),
    ]:
        c = pi * phi(d / 2) * (-l / 2).exp() * att
        a, b = poly(d, l / d)
        lt("outgoing quadratic " + ca, c * a, ca)
        lt("outgoing cubic " + cb, c * b, cb)
        if d > A("7.2"):
            lt("late outgoing constant", c * d / 2, ".00041")

    # Integral of (h-t) gamma(q+t)/gamma(q) from 0 to b.
    def tri(q, h, b):
        return ((q + h) * (G(q) - G(q + b)) - 25 * (g(q) - g(q + b))) / g(q)

    # All quantities are evaluated at reference radius R(z).
    # The next two reference switches are q and s.
    def early(z):
        r = R(z)
        y = N(z)
        d = y - z
        p = z - R(-z)
        q = z + r
        s = y + R(y)
        d2 = N(y) - y
        h = H(z, r)
        w = A("7.93") - h
        v = (A("7.93") + h) / 2 - A("2.125") / w
        n, m1, _ = moments(q)
        mu = m1 / n
        ell = (G(p) / n - 1).log()
        rho = ell / d
        B = (
            d
            * pi
            * phi(d / 2)
            * (ell / 2 - rho**2 / 2).exp()
            * (4 + (-5 * pi**2 * (1 - rho**2) / (2 * d * d)).exp())
            / 5
        )
        C = A(".04") * (d - h) * (d + h - 2 * r - 2 * mu)
        T = A(".08") * w * moments(z + v)[1] / n
        P = A(".04") * moments(z + A("7.93"))[2] / n
        S = A(".08") * A("7.09") * (moments(s)[1] + A(".075") * G(s)) / n
        Z = A(".17") - C - B - T - P + S
        f = B * (-ell).exp()
        sig = G(s) / n
        D = z + N(-z)
        a = D / 2
        u = A(".222") * p
        b = A(".239") * p
        Cj = pi * phi(a) * ((u - (u / D) ** 2) / 2).exp()
        Cs = A(".936") * pi * phi(a) * ((b - (b / D) ** 2) / 2).exp()
        low = Cj * (-A("5.1") / D**2).exp() * (a + A(".51") * u / D)
        high = Cs * (a + b / D)
        alpha = Cs * a * (a * a - 3) / 2
        coeff = Cs * ((a * a - 6) * a * a + 6) / 6
        f0 = A(".04") * (r * r - (h - r) ** 2) - A(".17")
        slope = hazard(q) * (1 + Rp(z)) - hazard(p) * (1 + Rp(-z))
        ratio = n / G(p)
        Lprime = slope / (1 - ratio)
        dp, dpp = derivatives(z)
        hp = A(".052") + A(".0008") * r + beta(z) * Rp(z)
        return SimpleNamespace(**locals())

    a, b = early(za), early(A(17))
    gt("next reference odds", (1 / A(".013") - 1).log(), "4.32")
    gt(
        "second-edge half-width saving",
        A("5.77") * A("14.3") / (2 * A("21.2") * (A("21.2") ** 2 + A("14.3") ** 2).sqrt()),
        ".075",
    )
    lt("strip h", A(".036") * (A("4.81") - A(".08") * za), ".153")
    strip_h = A(".153")
    # Uniform error from below after removal of the last neighbor.
    lt(
        "strip negative error",
        A(".64") * A(".004") * strip_h**2
        + A(".019") * strip_h**3
        + (3 * A(".019") * strip_h**2 + A("3.28") * A(".004") * strip_h) ** 2,
        ".00015",
    )
    lt(
        "last edge and omitted target tail",
        pi * A("7.5") * phi(A("7.5") / 2) * (a.sig * G(a.s + A("6.8")) / a.n).sqrt()
        + A(".16691") * G(a.s + A("13.6")) / a.n,
        ".00001",
    )
    bounds("w at reference switches", b.w, a.w, ".81", "1.44")
    gt("early v lower clearance", b.v - b.r, 0)
    gt("early v upper clearance", a.h - a.v, 0)
    bounds("early R", a.r, b.r, "3.444", "3.748")
    bounds("first spacing", a.d, b.d, "6.745", "7.288")
    bounds("next spacing", a.d2, b.d2, "7.09", "7.83")
    bounds("spacing slope", a.dp, b.dp, ".042", ".068")
    bounds("spacing curvature", b.dpp, a.dpp, ".0018", ".00345")
    bounds("q prime", 1 + Rp(za), 1 + Rp(17), "1.026", "1.036")
    bounds("p prime", 1 + Rp(-17), 1 + Rp(-za), ".979", 1)
    lt("q second derivative", Rpp(za), ".00130")
    lt("minus p second derivative", Rpp(-za), ".00223")
    lt("H second derivative", A(".0016") * Rp(17) + beta(17) * Rpp(za), ".00044")
    gt("Delta prime", a.dp - a.hp, "-.0203")
    bounds("early H slope", a.hp, b.hp, ".062", ".066")
    bounds(
        "early H error",
        b.d - b.h - (b.dp - b.hp) * (17 - za),
        max(a.d - a.h, b.d - b.h),
        0,
        ".254",
    )
    bounds("log ratio slope", a.Lprime, b.Lprime, ".258", ".313")
    bounds("early rho", a.rho, b.rho, ".370", ".720")
    lt("maximum B", b.B, ".122")
    lt("next surviving mass", a.sig, ".013")
    lt("largest excess mean", a.mu, "1.79")
    lt(
        "coefficient of next group",
        A("1.04") + A(".015") + A(".122") * ((A("7.288") / 2) ** 2 - 3) / (4 * (1 - A(".013"))),
        "1.38",
    )
    for i, (l, h) in enumerate([(a, early(A(11))), (early(A(11)), b)]):
        key = "log tail %d " % (i + 1)

        def second(x, y):
            return (
                hazard1(x.q) * (1 + Rp(x.z)) ** 2
                - hazard1(y.p) * (1 + Rp(-x.z)) ** 2
                + hazard(x.q) * Rpp(y.z)
                + hazard(x.p) * Rpp(-y.z)
            )

        gt(key + "S second derivative", second(l, h), [".0045", ".0041"][i])
        lt(key + "S second derivative", second(h, l), ".016")
        lt(key + "exponential loss", l.ratio * l.slope**2, [".0044", ".0022"][i])
    gt("S slope", a.slope, ".239")
    lt("S inverse exponential", a.ratio, ".076")
    mid = early(A("12.5"))
    gt("midpoint L slope", mid.Lprime, ".283")
    lt("midpoint d slope", mid.dp, ".0574")
    for i, (l, h) in enumerate([(a, mid), (mid, b)]):
        gt(
            "log B derivative part %d" % i,
            (A(".5") - h.rho / l.d) * l.Lprime - (h.d / 4 - 1 / h.d - l.rho**2 / h.d) * h.dp,
            0,
        )
    lt(
        "chi curvature loss",
        pi**2
        / A("6.745") ** 2
        * (
            (2 * A(".72") ** 2 - 1) * A(".00345") / A("6.745")
            + (3 + 6 * A(".72") ** 2) * (A(".068") / A("6.745")) ** 2
        ),
        ".0002",
    )
    gt("excess mean slope", (25 * hazard1(a.q) - 1) * A("1.036"), "-.110")
    lt("excess second derivative", 2 * A("1.79") ** 3 * A("1.036") ** 2 / 625, ".020")
    gt("negative log n curvature", hazard1(a.q) * A("1.026") ** 2, ".0376")
    gt(
        "log T curvature",
        A(".0376")
        - A(".97") ** 2 / 25
        - A(".00044") / A(".81")
        + (A("4.25") * (A(13) / 25) - A("1.44")) * A(".062") ** 2 / A("1.44") ** 3,
        0,
    )
    lt(
        "combined C and B curvature",
        (A(".122") * A("1.69") - A(".08") * (A("3.30") - A("1.79"))) * A(".00345")
        + A(".122") * (A(".273") * A(".068") ** 2 + A(".047") ** 2 + A(".0002"))
        + A(".08")
        * (A("2.5") * A(".00044") + A(".254") * (A(".0013") + A(".020")) + A(".0203") * A(".302")),
        ".0019",
    )
    lt("early strip chord", A(".000521") * (A(".063") * 9 / 8).exp(), ".00058")
    lt("omitted mass increment in rho", -(1 - A(".013")).log() / A("6.745"), ".002")
    lt("coefficient ratio", (A("1.38") ** 2) / (A("1.38") - A(".012")), "1.40")
    lt("excess mean at next switch", 25 * hazard(a.s) - a.s, "1.25")
    lt("log S contribution", A(".47") ** 2 + A(".045"), ".27")
    gt("incoming common width slope", 2 * mean0(A("6.588")) / 25, ".227")
    lt(
        "incoming chord slope",
        (
            (G(A("13.65") - A("6.78")) - G(A("13.65")))
            / (G(A("13.65")) - G(A("13.65") + A("6.78")))
        ).log()
        / A("13.65"),
        ".239",
    )
    lt("width correction slope", 2 * b.D / (A("21.2") ** 2 * A("6.588")), ".005")
    lt("maximum incoming slope", -derivatives(A(-17))[0], ".049")
    lt("maximum incoming cubic", b.coeff, ".182")
    lt("early predictor at switch", A(".036") * (A("4.81") + A(".14") * 17), ".260")
    t = A(".260")
    u = A(".004")
    e = A("2.64") * u + A(".019") + 4 * (A(".019") + u) ** 2
    Bt = 3 * A(".182") * t * t + A("3.28") * u * t
    Btp = 6 * A(".182") * t + A("3.28") * u
    lt(
        "early f slope loss",
        A(".085") + A(".036") * (2 * e * t + 3 * A(".182") * t * t + 2 * Bt * Btp) + A(".08") * t,
        ".115",
    )
    lt("early reference displacement", A(".038") / A(".20"), ".2")
    lt("early density tangent", (b.q * A(".038") / (25 * A(".20"))).exp(), "1.2")
    for j, r in enumerate([A("2.16"), A(3), A("4.2"), A("4.81")]):
        gt(
            "early j slope %d" % j,
            A(".08") * r
            - A(".115")
            + A(".08")
            * (
                A(".418") * (A("5.524") - A(".718") * r)
                - A(".39") / (A("1.901") - A(".291") * r) ** 3
            ),
            ".20" if j in (1, 2) else 0,
        )

    # These are the four chord intervals in the proof. Each endpoint
    # error uses bounds covering that whole interval.
    points = [a, early(A(9)), early(A("11.5")), early(A(14)), b]
    for i, (l, h) in enumerate(zip(points, points[1:])):
        key = ["[7.30,9] ", "[9,11.5] ", "[11.5,14] ", "[14,17] "][i]
        p2, p3 = poly(h.d, h.rho + A(".002"))
        a0 = l.f * p2 / l.d
        b0 = l.f * p3 / l.d
        u = A(".036") ** 2 * variance(l.p, W(h.z))
        lt(key + "outgoing coefficients", max(a0, b0), ".019")
        lt(key + "reference variance", u, ".004")
        gt(key + "F lower bound", h.f, ".00045")
        e1 = u * h.B / l.d * ((1 + 4 * a0 + 8 * u) * p2 + A(".278") * p3)
        e2 = (
            pi
            * l.d2
            * phi(l.d2 / 2)
            * l.sig.sqrt()
            * (-(((1 / l.sig - 1).log() / h.d2) ** 2) / 2).exp()
        )
        strip = (
            A(".5")
            + A(".32") * u * u / h.f
            + ((1 + 4 * a0 + 8 * u) * p2 + A(".153") * p3) * A(".153") ** 2 / l.d
        )
        lt(key + "strip factor", strip, ".61")
        for k, side in [(l, "left"), (h, "right")]:
            lt(
                key + side + " strip error",
                g(k.z - A("4.81")) * (A(".61") * k.f) ** 2 / A(".16") / k.n,
                ".000521",
            )
        cost = (
            e1
            + e2
            - A(".0016") / A("1.40") * (1 - l.sig) * variance(h.q, W(l.y))
            + A(".00058")
            + A(".00001")
            + A(".000036")
        )
        lt(key + "reference error", cost, ".0014")
        b1 = h.coeff
        t = A(".036") * (h.r + A(".14") * h.z)
        k0 = A(".04") / (A("1.04") + a0 + h.alpha)
        e = A("2.64") * u + a0 + 4 * (a0 + u) ** 2
        Bt = 3 * b1 * t * t + A("3.28") * u * t
        dz = h.z - l.z
        # The credit contains -.000036 * bar G(Q), whose mass derivative is positive.
        jlo = (
            min(l.f0, h.f0)
            - A(".0009") * dz**2 / 8
            + A(".08") * beta(l.z) * tri(h.q, l.h - l.r, h.v - h.r)
            + l.low
            - e * t * t
            - b1 * t**3
            - Bt**2
            - A(".04") * A(".036") * (h.r + A(".14") * h.z) ** 2
            + A(".000036")
        )
        jhi = (
            max(l.f0, h.f0)
            + A(".08") * beta(h.z) * tri(l.q, h.h - h.r, l.v - l.r)
            + h.high
            + A("1.32") * u * u
            + 2 * b1 * u * u.sqrt()
            - A(".04") * k0 * (l.r + A(".08") * l.z) ** 2
            + A(".000036")
        )
        jmax = [".016", ".022", ".027", ".038"][i]
        lt(key + "maximum absolute j", max(abs(jlo), abs(jhi)), jmax)
        debit = [".0019", ".0025", ".0032", ".0053"][i]
        lt(key + "total debit", A(".0014") + 3 * hazard(h.q) * A(jmax) ** 2, debit)
        t = [za, A(10), A("12.5"), A(14)][i]
        q = t + R(t)
        val = A(".00000146") / G(q)
        slope = val * hazard(q) * (1 + Rp(t))
        pair = [(".0010", ".0033"), (".0027", ".0033"), (".0024", ".0027"), (".0029", ".0090")][i]
        for k, side, target in zip([l, h], ["left", "right"], pair):
            gt(key + side + " tangent margin", k.Z - A(debit) + val + slope * (k.z - t), target)
        cb = [".0045", ".0034", ".0025", ".0022"][i]
        lt(key + "Z curvature", A(".0019") + A(".27") * l.S, cb)
        gt(
            key + "chord clearance",
            A(pair[0]).sqrt() + A(pair[1]).sqrt() - dz * (A(cb) / 2).sqrt(),
            0,
        )

    # Continue at the later reference switch. Here all costs use density units.
    q = b.q
    n, m1, m2 = moments(q)
    den = g(q)
    gap = b.y - q
    lt("late mass ratio", n / den, "1.15")
    bounds("late next gap", gap, R(-N(26)), "3.54", "3.87")

    def cutoff(r):
        return A("7.695") + A(".23") * (r - A("3.5")) - A(".21") / A(".16")

    # In P the credit and the first control cost share a translated density.
    v = cutoff(b.r) - b.r
    lt("late cutoff distance", v, "2.693")
    control = A(".04") * (m2 - 2 * gap * m1 + gap**2 * n) / den
    gt("late P intercept", A(".21") * tri(q, v, v) - control, ".0785")
    gt("late reference switch", q, "20.74")
    lt("late radius derivative", Rp(26), ".04")
    lt("late gap derivative", -Rp(-34) * A("1.08"), ".041")
    lt(
        "late quadratic maximum",
        A(".21") * A("2.693") - A(".04") * A("3.54")**2
        + (A(".08") * A("3.54") - A(".21"))**2 / A(".16"),
        ".098",
    )
    lt(
        "late P derivative loss",
        A("1.15") * (A(".21") * A(".77") * A(".04") + A(".08") * A("3.87") * A(".041"))
        + A(".098") * A("1.04") / 25 * (25 / A("20.74"))**2,
        ".029",
    )

    def Ed(z):
        return ((z + R(z)) * (1 + Rp(z)) - (z - R(-z)) * (1 + Rp(-z))) / 25

    bounds("late spacing derivative", b.dp, derivatives(A(26))[0], ".067", ".080")
    bounds("late E derivative", Ed(A(17)), Ed(A(26)), ".324", ".384")
    e0 = (q**2 - b.p**2) / 50
    gt("late E intercept", e0, "4.884")
    for j, p in enumerate([A("13.64"), A("22.41")]):
        gt(
            "late odds correction " + str(j),
            ((p + A("7.10")) / (p + 25 / p) - (-A("4.884")).exp()).log(),
            ".18",
        )
    gt("late odds clearance", A("4.884") + A(".18") - A(".69") * b.d, 0)
    lt(
        "late binary prefactor",
        pi * b.d * phi(b.d / 2) * (e0 / 2).exp() * (G(b.p) * n / (g(b.p) * den)).sqrt(),
        ".19",
    )
    lt("late binary intercept", A(".19") * (-(A(".69") ** 2) / 2).exp(), ".150")
    lt("late binary growth", A(".192") - A(".067") * (A("7.287") / 4 - 1 / A("7.287")), ".083")
    bounds("late incoming spacing", b.D, N(-26) + 26, "6.877", "7.400")
    gt("late incoming tangent slope", -derivatives(A(-17))[0], ".048")
    for i, tau in enumerate([A(0), A(9)]):
        key = "late endpoint %d " % i
        z = 17 + tau
        lt(key + "incoming spacing", z + N(-z) - A(".058") * tau, "6.878")
        lt(key + "incoming width", W(A("10.123") + A(".952") * tau) - A(".048") * tau, "6.78")
        lt(
            key + "incoming odds",
            (A("13.647") + A(".98") * tau) * (A("6.78") + A(".048") * tau) / 25 - A(".31") * tau,
            "3.705",
        )
        lt(
            key + "incoming constant",
            A(".0188") * (A(".073") * tau).exp() * (A("3.98") + A(".079") * tau) - A(".011") * tau,
            ".075",
        )
        lt(
            key + "density ratio coefficient",
            (((z + R(z)) ** 2 - (z - A("4.81")) ** 2) / 50 - A(".40") * tau).exp(),
            284,
        )
        r = A("3.748") + A(".038") * tau
        top = (
            A(".04") * r * r
            - A(".00088") * (r + A(".08") * z) ** 2
            + A(".075")
            + A(".011") * tau
            + A(".0008")
            - A(".21") * (cutoff(r) - r)
            + A(".0599")
        )
        lt(key + "inward j", top - A(".031") * tau, ".11")
    lt(
        "incoming C intercept",
        pi * phi(A("6.877") / 2) * ((A("3.705") - (A("3.705") / A("6.877")) ** 2) / 2).exp(),
        ".0188",
    )
    lt("incoming C growth", A(".31") / 2 - A(".048") * A("6.877") / 4, ".073")
    lt("incoming C maximum", A(".0188") * (A(".073") * 9).exp(), ".0364")
    lt("incoming alpha", A(".0364") * A("3.70") * (A("3.70") ** 2 - 3) / 2, ".72")
    lt("incoming beta", A(".0364") * ((A("3.70") ** 2 - 6) * A("3.70") ** 2 + 6) / 6, ".68")
    # Divide the pointwise cubic bound by x before bounding x.
    lt(
        "incoming beta to constant ratio",
        ((A("3.70") ** 2 - 6) * A("3.70") + 6 / A("2.49")) / 6,
        "5.5",
    )
    gt("late next spacing", b.d2, "7.8")
    gt("late common width", W(b.y), "7.55")
    lt("late outgoing tail ratio", G(q + A("7.55")) / g(q + A("7.55")), ".89")
    lt(
        "late outgoing pair",
        pi
        * A("7.8")
        * phi(A("3.9"))
        * (A("1.15") * A(".89") * (-A("7.55") * (A("41.48") + A("7.55")) / 50).exp()).sqrt(),
        ".00013",
    )
    lt("late omitted tail", G(q + 3 * A("7.55")) / den, ".00001")
    lt("late variance", A(".036") ** 2 * variance(b.p, W(26)), ".0031")
    u = A(".0031")
    aplus = A(".0027")
    bplus = A(".0038")
    Pplus = (1 + 4 * aplus + 8 * u) * aplus
    lt(
        "late missing neighbor",
        u * (Pplus + A(".278") * bplus + (4 * u - A(".32")) * u),
        ".0000091",
    )
    lt(
        "late E0",
        A(".00041") + A(".32") * u * u + (Pplus + A(".153") * bplus) * A(".153") ** 2,
        ".0005",
    )
    lt("late M intercept", G(b.p) / den, 219)
    lt("late fixed errors", 2 * A(".00013") + A(".00001"), ".0004")
    lt("late combined strip", 219 * A(".0000091") + 284 * A(".0005") ** 2 / A(".16"), ".0027")
    t = A(".278")
    lt("late squared term", (A("2.64") * u + aplus + 4 * (aplus + u) ** 2) * t * t, ".001")
    lt("late incoming cubic", A("5.5") * (t**3 + 18 * A(".68") * t**4), ".54")
    lt("late residual square", 2 * (A("3.28") * u * t) ** 2, ".00002")
    lt("late switch error", A("1.32") * u * u + 2 * A(".68") * u * u.sqrt(), ".0008")
    r = A("3.747")
    gt(
        "outward j at R",
        A(".04") * r * r
        - A(".00144") * (r + A("2.91")) ** 2
        - A(".002")
        - A(".21") * (cutoff(r) - r),
        "-.071",
    )
    gt(
        "outward slope",
        A(".08") * r - A(".00288") * (r + A("2.91")) - A(".085") + A(".77") * A(".21"),
        ".35",
    )
    lt("inward tail term", A(".23") * A(".21") * G(A("19.16")) / g(A("19.16")), ".0599")
    gt(
        "inward secant",
        (A(".04") - A(".00088")) * (r + A("2.16"))
        - 2 * A(".00088") * A(".08") * 26
        - A(".085")
        + A(".77") * A(".21"),
        ".30",
    )
    lt("inward exponent intercept", A("30.1") * A(".11") / (25 * A(".30")), ".45")
    lt("inward exponent slope", A("30.1") * A(".031") / (25 * A(".30")), ".125")
    lt("inward squared coefficient growth", 2 * A(".031") / A(".11") + A(".125"), ".69")
    lt(
        "inward loss factor",
        A(".11") ** 2 / A(".30") * ((A(".45")).exp() - 1 - A(".45")) / A(".45") ** 2,
        ".024",
    )
    lt("outward loss", A(".071") ** 2 / A(".70"), ".024")
    compare("late constant balance", F(".0785") - F(".0004"), "==", ".0781")
    gt("late allowance growth", q * (1 + Rp(17)) / 25, ".82")
    gt("late allowance", A(".00000146") / den, ".1002")
    gt("late surplus", A(".0781") - A(".150") - A(".0027") - A(".024") + A(".1002"), 0)
    gt(
        "late derivative clearance",
        A(".1002") * A(".82")
        - A(".029")
        - A(".150") * A(".083")
        - A(".0027") * A(".40")
        - A(".024") * A(".69"),
        0,
    )


def check_predictor_moment():
    """Exact coefficient check for the four interval choices in S5.5."""
    from flint import fmpq_poly

    # u = 1+x, d = D/u, c = s+d, lambda = v/u.
    u = fmpq_poly([1, 1])
    D = fmpq(291, 100)
    a, b = fmpq(19, 10), fmpq(481, 100)
    M = b**2 / 3
    for left, right, floor in [(a, a, 38), (b, b, 97), (a, b, 4), (b, a, 26)]:
        s, h = (right - left) / 2, (right + left) / 2
        minima = []
        for v in (10 * D / 41, D / 2):
            uc = u * s + D
            u2T = (h * v) ** 2
            poly = u * (
                (u**2 * (M - h**2) - uc**2) * (15 * u**2 + 16 * u2T / 13)
                + 2 * h**2 * (u**2 + uc * v) * (5 * u**2 + u2T / 13)
            )
            assert poly.degree() == (3 if left == right == b else 5)
            minima.append(min(F(str(c)) for c in poly.coeffs()))
        label = f"moment coefficients on [-{left}, {right}]"
        report("S5.5", label, min(minima), ">", floor)


def check_curvature():
    """Exact inequalities and directed elementary values used by the common cap."""
    from flint import arb as A

    def c(t):
        return A(str(t))

    def f(t):
        return (1 + (t / c(21.2)) ** 2).sqrt()

    def r(z):
        return z + c(2.244) + f(z + c(6.8))

    def ell(z):
        return -r(-z)

    def p(t):
        return (A.pi() / 2).sqrt() * (-t * t / 2).exp()

    assert r(c(-3.30)) < 0 and ell(c(4.70)) > r(c(-3.30))
    assert r(c(26)) < c(30.1) and ell(c(34)) > r(c(26))
    assert ell(c(26)) > r(c(18.6)) and ell(c(3.24)) < 0
    s = (1 + 1 / c(21.2)) * c(30.1) / 25
    assert s < c(1.27)
    s = c(1.27)
    x = 4 + s
    coeff = [
        p(c(3.244)) * (12 * x + 4 + 3 * s) / 2,
        p(c(3.244)) * (10 * x * x + 6 * s * x + 3) / 6,
    ]
    assert all(v < c(0.48) for v in coeff)
    report("S5.5", "outgoing nominal coefficient cap", max(coeff), "<", "0.48")
    z = c(26)
    w = (1 + 1 / c(21.2)) / 25
    assert 1 / c(21.2) ** 2 * (z - c(3.7)) / f(z - c(3.7)) < w
    assert (z - c(3.244)) * w < 1
    v0 = c(2.244) + f(z - c(3.7)) - w * (z - c(3.244))
    assert v0 > c(2.74)
    v = c(2.74)
    a = c(3.70)
    coeff = [
        p(v) * (a * a - 3) * (a + 3 * v) / 8,
        p(v) * ((a * a - 6) * (a * a + 3 * v * v) / 4 + 3) / 6,
    ]
    assert all(w < c(0.48) for w in coeff)
    report("S5.5", "incoming floor", v0, ">", "2.74")
    report("S5.5", "incoming nominal coefficient cap", max(coeff), "<", "0.48")
    h = c(0.48)
    sd = lambda t: 10 / (9 * (c(1.04) + t))
    r2 = sd(h) ** 2 * (1 + 5 * (h + c(0.012)))
    r3 = sd(c(0.302)) ** 3 * (1 + c(7.5) * (c(0.302) + c(0.012)))
    r0 = sd(h) ** 2 * (h + c(0.012)) * (1 + c(2.5) * (h + c(0.012)))
    assert r2 < c(1.91) and r3 < c(1.91) and r0 < c(0.6)
    report("S5.5", "scaled quadratic and cubic coefficients", max(r2, r3), "<", "1.91")
    report("S5.5", "scaled negative part", r0, "<", "0.60")


    def c(x):
        return x if isinstance(x, A) else A(str(x))

    def high(*x):
        w = c(x[0])
        for v in x[1:]:
            w = w.max(c(v))
        return w

    def low(*x):
        return -high(*[-c(v) for v in x])

    def pos(x):
        return high(x, 0)

    def neg(x):
        return pos(-x)

    def exp(x):
        return c(x).exp()

    def phi(x):
        return exp(-x * x / 2) / (2 * A.pi()).sqrt()

    def mass(d, L):
        return d * A.pi() / 4 * phi(d / 2 + L / d)

    def vals(s):
        return [A(x) for x in s.split()]

    class I:
        def __init__(self, a, b=None):
            if isinstance(a, I):
                self.lo, self.hi = a.lo, a.hi
            else:
                self.lo = c(a)
                self.hi = self.lo if b is None else c(b)
                assert not self.lo > self.hi, (a, b)

        def __add__(self, b):
            b = I(b)
            return I(self.lo + b.lo, self.hi + b.hi)

        __radd__ = __add__

        def __neg__(self):
            return I(-self.hi, -self.lo)

        def __sub__(self, b):
            return self + -I(b)

        def __rsub__(self, b):
            return -self + b

        def __mul__(self, b):
            b = I(b)
            t = self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi
            return I(low(*t), high(*t))

        __rmul__ = __mul__

        def __pow__(self, n):
            if n % 2:
                return I(self.lo**n, self.hi**n)
            return I(high(0, self.lo, -self.hi) ** n, high(abs(self.lo), abs(self.hi)) ** n)

        def __abs__(self):
            return high(abs(self.lo), abs(self.hi))

        def __repr__(self):
            return "[%.6f,%.6f]" % (float(self.lo), float(self.hi))

    def tail(x):
        if x < 0:
            return 1 - tail(-x)
        if not x > 10:
            from math import factorial

            a = -x * x / 50
            f = sum(a**i / (factorial(i) * (2 * i + 1)) for i in range(13))
            return c(".5") - phi(A(0)) * x / 5 * f.union(f + a**13 / (factorial(13) * 27))

        # Use the two quadratic bounds for r_12 in S5.3.
        def root(b):
            return 650 / (x + (x * x + 1300 * b).sqrt())

        v = root(A(14) / 13).union(root(A(1)))
        for j in range(11, -1, -1):
            v = 25 * (j + 1) / (x + v)
        return 5 * phi(x / 5) / (x + v)

    def gate(x, w):
        return (tail(x) - tail(x + w)) * 5 / phi(x / 5)

    def geometry(d, D, z, Z, cut):
        a = high("-.96", z + d / 2 - c(".6"))
        b = low("21.81", Z + D / 2 + c(".6"))
        w, v = d / 2 + c("1.30"), d / 2 + c("1.56")
        W, V = D / 2 + 5, low("9.62", D / 2 + c("5.41"))
        top = (gate(-b, W) / gate(b, v)).log()
        bottom = (gate(-a, w) / gate(a, V)).log()
        a = high(a, cut)
        lcut = (gate(-a, W) / gate(a, v)).log()

        def outer(l, r, u, U):
            t = (3 * l + r) / 4
            f = gate(-t, u)
            slope = t / 25 + (1 - exp((2 * t - u) * u / 50)) / f

            def end(x):
                return (
                    exp((2 * x * u - u * u) / 50)
                    * ((gate(x, U) / f**3).sqrt())
                    * exp(-3 * slope * (x - t) / 2)
                )

            return high(end(l), end(r))

        def middle(x):
            return 1 / gate(-x, w) + 1 / gate(x, v)

        return (
            bottom,
            top,
            lcut,
            outer(a, b, w, V),
            high(middle(a), middle(b)),
            outer(-b, -a, v, W),
            a,
        )

    def caps(a, t, p):
        # x=a_actual+L_actual/d_actual >= a-t
        z = a - t
        v = z
        y = a
        X = v + p * t
        Y = p * y * y + (1 - p) * v * v
        q = (1 - p) ** 2
        p2 = (y * y - 4) * X + y - (3 + t * v) * t * q
        p3 = (y * y - 6) * Y + 3 - (6 + t * v) * t * v * q
        dp3 = 2 * y * Y + 2 * (y * y - 6) * X - (6 + 2 * t * v) * t * q
        return A.pi() * phi(v) * p2 / 2, A.pi() * phi(v) * high(p3, dp3 / v) / 6

    def jets(d, D, l, L):
        a = d / 2
        p, q = 10 / (d**2 + 10), 2 / (d**2 + 2)
        x = a + l / d
        T = neg(l) / d
        s = pos(L) / d
        r = 8 / (1 + 10 / D**2).sqrt() / D**2
        assert (
            (max(abs(l), abs(L)) < d or max(abs(l), abs(L)).overlaps(d))
            and x > c("2.2")
            and a > 3 * T
        )
        W = D / d
        Xw = a + pos(L) / d - neg(L) * d / D**2
        H = high(a, Xw)
        e2 = ((1 - 2 * r) * (Xw**2 - 1 / W**2) + (1 + 2 * H * T) * q + 4 * r * H * p * s) / 2
        e3 = (
            (1 - 3 * r) * (Xw**3 - 3 * Xw / W**2)
            + (3 * H + 3 * H**2 * T) * q
            + 9 * r * H**2 * p * s
        ) / 6
        f2 = ((a * a - 4 / W**2) * H + a + 3 * s) / (2 * d)
        f3 = ((a * a - 6 / W**2) * H * H + 6 * s * H + 3) / (6 * d)
        a1, b1 = caps(a, T, p)
        return (
            (mass(D, L) * mass(d, L)).sqrt() * (1 - 1 / d**2),
            mass(d, l),
            I(0, a1),
            I(0, b1),
            I(0, e2),
            I(-1, e3),
            I(0, f2),
            I(0, f3),
        )

    def side(data, Kop, L, cost, p, q, A0, B0, Bo):
        _, K, a, b, e, g, f, h = data
        G = cost * (1 + exp(-L))
        chi = a - I(0, A0 + c(".012"))
        Z = 1 - 5 * chi
        Y = 1 - c("7.5") * chi
        Z = I(low(0, Z.lo), low(Z.hi, c("1.91")))
        Y = I(low(0, Y.lo), low(Y.hi, c("1.91")))
        both = I(p.lo, q.hi)
        u = I(0, ".00591")
        mean = I("-.1", ".1")
        var = I(0, ".01")

        def ht(r, s, t, ave=False):
            z = Z * r
            y = Y * s - c("7.5") * b * r
            if ave:
                return (
                    (z + y * t) * var
                    - (y + 2 * s) * u * mean
                    - c("11.25") * b * s * I(0, var.hi * abs(t) ** 2 + u.hi**2)
                )
            return (
                z * t**2
                + y * t * (t**2 - u)
                - 2 * s * u * t
                - c("11.25") * b * s * (t**2 - u) ** 2
            )

        P0 = 2 * e + 3 * g * both
        V = I(0, c(".625") * K * (c(".1") * abs(P0) + 3 * abs(g) * u.hi) ** 2)
        pay = I(0, 2 * cost / Kop)
        offset = V + pay * var * abs(both) ** 2 - ht(e - c(".5") * f, g - c(".5") * h, both, True)
        other = c(".5") * ht(f, h, both, True) + V

        def aux(t):
            return ht(e, g, t) + offset - pay * t**4

        def slope(t):
            d = low(c("-.60"), chi.hi * (1 - c("2.5") * chi.hi))
            return (
                2 * I(d, ".10") * t
                + b * Y * (3 * t**2 - u)
                - 2 * b * u
                - I(0, 8 * G) * t**3
                - c("22.5") * b**2 * t * (t**2 - u)
            )

        def nom(t, coef):
            w = -c("1.64") * u
            return (2 * w * t + 3 * coef * (t**2 - u)) * (1 - 4 * w - 12 * coef * t)

        h1 = slope(p).hi
        h2 = slope(q).lo
        dp = c(".065") - c(".036") * pos(h1 - nom(p, I(0, B0)).lo)
        dq = c(".036") * low(0, h2 + nom(q, I(-Bo, 0)).lo)
        return aux(p), aux(q), dp, dq, other

    cases = """5.8 6.4 -.64 2.4 1 -1
    5.8 6.1 2.4 3.75 1 7
    6.1 6.4 2.4 4.5 1 7
    6.4 8.26 -.64 4.3 3 -1
    6.4 6.75 4.3 6.08 3 13
    6.75 8.26 4.3 6.75 3 13""".splitlines()

    def check(row, targets):
        d, D, l, L, j, cut = vals(row)
        z = c("-3.75")
        Z = A(17) if j == 3 else A(10) if D < c("6.2") else A(12)
        lowL, highL, lg, rp, rq, rs, a = geometry(d, D, z, Z, cut)
        assert l < lowL if cut < 0 else lg < l, (row, lowL, lg)

        if cut > 0:
            assert highL < L
        else:
            assert (j == 1 and L.overlaps(c("2.4"))) or (j == 3 and L.overlaps(c("4.3")))
        b = high(z, a - D / 2 - c(".6"))
        off = [
            I(low(c(".14") * b, c(".08") * b), c(".14") * Z),
            I(-low(c(".14") * (Z + D), c("2.91")), -c(".08") * (a + d / 2 - c(".6"))),
        ]
        val = [jets(d, D, l, L), jets(d, D, -L, -l)]
        k = I(0, ".036")
        cost = c(".00125")
        mid = c(".04")

        def item(i):
            p = (off[i] - I("1.9", "4.4" if not i else "4.81")) * k
            q = (off[i] + I(d / 2 - c(".6"), D / 2 + c(".6"))) * k
            A0, B0, Bo = vals(".48 .48 .48")
            return side(val[i], val[1 - i][0], l if i == 0 else -L, cost, p, q, A0, B0, Bo)

        p, x, h, xq, u = item(0)
        s, y, w, yq, v = item(1)
        t = (
            c(".08") * d
            - c(".17")
            - mid
            + xq
            + yq
            - c(".08") * c(".036") * (D + pos(Z * c(".06") - c(".08") * d))
        )
        p, x, y, s = (
            abs(I(0, 1) + p + v),
            abs(I(0, 1) + x + v),
            abs(I(0, 1) + y + u),
            abs(I(0, 1) + s + u),
        )
        k = c(".8")
        p, x, y, s = [v * k + (1 - k * k) / (2 * k) for v in (p, x, y, s)]

        assert h > 0 and t > 0 and w > 0
        A0 = rp * p * p / h + rs * s * s / w
        B = rq * x * x / t
        C = rq * y * y / t
        # Test the published upper coefficients before using them in the loss.
        for name, value, limit in zip(("A", "B", "D"), (A0, B, C), targets[:3]):
            report(
                "S5.5", f"{name} over d and L endpoints {row.rsplit(' ', 2)[0]}", value, "<", limit
            )
        A0, B, C = map(c, targets[:3])
        assert A0**2 < 36 * B * C and d / 2 - high(abs(l), abs(L)) / d > 2

        def bound(L):
            return (
                mass(d, A(0)) * exp(-L * L / (2 * d * d)) * (A0 + B * exp(-L / 2) + C * exp(L / 2))
            )

        rho = high(bound(l), bound(L))
        assert c(targets[3]) < c(".99")
        report(
            "S5.5",
            f"rho on [{row.split()[0]}, {row.split()[1]}], L in [{row.split()[2]}, {row.split()[3]}], (A,B,D) = ({', '.join(targets[:3])})",
            rho,
            "<",
            targets[3],
        )
        return rho

    targets = [
        ("20.02", "6.52", "5.17", "0.975"),
        ("15.51", "5.66", "4.29", "0.976"),
        ("17.17", "6.55", "4.43", "0.833"),
        ("33.57", "14.24", "7.72", "0.971"),
        ("20.30", "10.45", "5.19", "0.987"),
        ("28.76", "15.77", "6.16", "0.903"),
    ]
    losses = [check(row, bounds) for row, bounds in zip(cases, targets, strict=True)]
    report("S5.5", "maximum curvature loss", high(*losses), "<", "0.99")


def check_s56():
    """S5.6. Uniform Chebyshev enclosures for the two mean domains, both signs."""
    from contextlib import contextmanager
    from functools import lru_cache
    from math import comb, factorial
    from fractions import Fraction

    import flint
    from flint import arb as A, arb_poly as P, arb_mat as M, ctx

    # Polynomial arithmetic on Chebyshev modes T_i(Y) T_j(X).
    NX, NY = 23, 21

    @contextmanager
    def interval(degree):
        nonlocal NX, NY
        old = NX, NY
        NX, NY = degree, 0
        try:
            yield
        finally:
            NX, NY = old

    def cosines(n):
        return [[(A.pi() * i * (2 * j + 1) / (2 * n)).cos() for j in range(n)] for i in range(n)]

    def norm(seq):
        return sum(map(abs, seq), A(0)).upper()

    def co(a):
        return a if isinstance(a, A) else A(str(a))

    @lru_cache(None)
    def mats(n):
        g = M(cosines(n))
        h = M(g)
        for i in range(n):
            for j in range(n):
                h[i, j] = g[i, j] * ((2 if i else 1) / A(n))
        return g, h

    class C:
        """A polynomial in two real Chebyshev variables and an absolute error bound."""

        def __init__(self, v=0, err=0):
            if isinstance(v, C):
                self.p = v.p
                self.r = (v.r + err).upper()
            elif isinstance(v, M):
                self.p = v
                self.r = A(err).upper()
            else:
                self.p = M(NY + 1, NX + 1)
                self.p[0, 0] = co(v)
                self.r = A(err).upper()

        def plus(self, x):
            if isinstance(x, C):
                return C(self.p + x.p, self.r + x.r)
            b = M(self.p)
            b[0, 0] += co(x)
            return C(b, self.r)

        __add__ = plus
        __radd__ = plus

        def __sub__(self, x):
            return self + (-x)

        def __neg__(self):
            return C(-self.p, self.r)

        def __rsub__(self, x):
            return -self + x

        @property
        def c(self):
            return self.p[0, 0]

        def norm(self):
            return (self.n0() + self.r).upper()

        @lru_cache(40)
        def n0(self):
            return norm(self.p.entries())

        def span(self):
            return self.c + A(0, self.r + norm(self.p.entries()[1:]))

        @lru_cache(40)
        def poly(self):
            rows = []
            z = [A(0)] * (2 * NX)
            for v in self.p.tolist():
                rows.append(v[:0:-1] + [2 * v[0]] + v[1:] + z)
            rows[0] = [a * 2 for a in rows[0]]
            return P(sum(rows[:0:-1] + rows, []))

        def mul(self, b):
            if not isinstance(b, C):
                return C(self.p * co(b), self.r * abs(co(b)))
            q = self.poly() * b.poly()
            # product is symmetric in X,Y; only keep nonnegative modes.
            u = M(NY + 1, NX + 1)
            err = self.r * b.norm() + b.r * self.n0()
            for i in range(2 * NY + 1):
                off = (4 * NX + 1) * (2 * NY + i) + 2 * NX
                for j in range(2 * NX + 1):
                    v = q[off + j] / ((4 if i == 0 else 2) * (4 if j == 0 else 2))
                    if i <= NY and j <= NX:
                        u[i, j] = v
                    else:
                        err += abs(v)
            return C(u, err)

        __mul__ = mul
        __rmul__ = mul

        def __truediv__(self, b):
            return self * b.inv() if isinstance(b, C) else self * (1 / co(b))

        def __rtruediv__(self, b):
            return self.inv() * b

        def __pow__(self, n):
            if n == 0:
                return C(1)
            if n == 1:
                return self
            if n < 0:
                return self.inv() ** (-n)
            a = self ** (n // 2)
            return a * a * (self if n % 2 else 1)

        # The discrete cosine transform proposes a witness. Every use checks a residual.
        def fit(self, f):
            q, r = mats(NY + 1)
            x, y = mats(NX + 1)
            v = q.transpose() * self.p * x
            m = M([[f(x).mid() for x in row] for row in v.tolist()])
            return C(r * m * y.transpose())

        def inv(self):
            q = self.fit(lambda x: 1 / x)
            r = (1 - self * q).norm()
            assert r < 1, (r, self.span(), self.r)
            return C(q, r * q.n0() / (1 - r))

        def sqrt(self):
            q = self.fit(lambda x: x.sqrt())
            m = q.span().lower()
            if not m > 0:
                m = 1 / q.inv().norm()
                assert q.c > 0
            r = (self - q * q).norm()
            assert r < m * m, (r, m)
            return C(q, r / (m + (m * m - r).sqrt()))

        def exp(self):
            v = self - self.c.mid()
            k = v.norm()
            x = 1
            n = 20
            while k > x:
                x *= 2
            v = v / x
            k = k / x
            # Taylor polynomial of degree 20 evaluated in blocks of five
            co = [1 / A(factorial(j)) for j in range(n + 1)]
            p = [C(1), v, v**2, v**3, v**4]
            w = p[-1] * v
            f = C(co[-1])
            for j in range(15, -1, -5):
                f = f * w + sum(p[i] * co[j + i] for i in range(5))
            f = C(f, 3 * k**21 / A(factorial(21)))
            return (f**x) * self.c.mid().exp()

        def log(self):
            q = self.fit(lambda x: x.log())
            r = (1 - self * (-q).exp()).norm()
            assert r < 1, (r, self.span(), self.r)
            return C(q, r / (1 - r))

        def slack(self):
            q = self.fit(lambda x: 1 / x)
            return (1 - q * self).norm()

        # Nonvanishing on a connected set and a positive mean give a uniform sign.
        def positive(self, title):
            x = self.span().lower()
            if x > 0:
                return x
            e = self.slack()
            assert self.c > 0 and e < 1, (title, e, self.c, self.r)
            return (1 - e) / self.fit(lambda x: 1 / x).n0()

        def __str__(self):
            return (
                "("
                + self.c.str(7)
                + " +/- "
                + norm(self.p.entries()[1:]).str(4)
                + " e="
                + self.r.str(4)
                + ")"
            )

    def axes():
        x = M(NY + 1, NX + 1)
        y = M(NY + 1, NX + 1)
        x[0, 1] = 1
        if NY:
            y[1, 0] = 1
        return C(x), C(y)

    # Gaussian kernel derivatives from a single subtracted exponential.
    def gaussian_moments(n):
        """Absolute moments through order n of a standard normal."""
        m = [A(1), (2 / A.pi()).sqrt()]
        for i in range(2, n + 1):
            m.append((i - 1) * m[i - 2])
        return m

    def heat_center(D, L, m, mu, depth=9):
        """D^(j+1) (-partial_L)^j E K(D Z - L) for j = 0,...,m."""
        # Taylor coefficients of pi sec(pi t) - 1/(1/4 - t^2).
        pi = A.pi()
        sec = [pi]
        for i in range(1, depth):
            sec.append(
                -sum(
                    (-1) ** j * pi ** (2 * j) * sec[i - j] / factorial(2 * j)
                    for j in range(1, i + 1)
                )
            )
        b = [x - 4 ** (i + 1) for i, x in enumerate(sec)]
        x = L / D
        M = 2 * depth
        H = [A(1), x]
        for j in range(2, m + M):
            H.append(x * H[-1] - (j - 1) * H[-2])
        phi0 = (2 * pi).rsqrt()
        phi = phi0 * (-x * x / 2).exp()
        err = 2 * phi0 * (A(2) / 3) ** (M + 1) / D**M
        a = [
            phi * sum(u * H[2 * i + j] / D ** (2 * i) for i, u in enumerate(b))
            + A(0, err * mu[M + j])
            for j in range(m + 1)
        ]
        for sign in (-1, 1):
            v = (
                D
                * (D * D / 8 + sign * L / 2).exp()
                * ((D / 2 + sign * x) / A(2).sqrt()).erfc()
                / 2
            )
            for j in range(m + 1):
                a[j] += v
                v = sign * D * (phi * H[j] - v / 2)
        return a

    def heat(d, L, j=6, n=76):
        """Return derivatives in the log mass ratio via the heat equation."""
        D = d.c.mid()
        assert D > 0
        ell = L.c.mid()
        a = (ell - L) / D
        b = (d / D) ** 2 - 1
        assert b.norm() < 1
        mu = gaussian_moments(n + j + 30)
        h = heat_center(D, ell, n + j - 1, mu, 15)
        p = C(1)
        t = a
        v = [p * h[k] + a * h[k + 1] for k in range(j)]
        for i in range(2, n + 1):
            p, t = t, (a * t + b * p) / i
            v = [x + t * h[k + i] for k, x in enumerate(v)]
        for k in range(j):
            u = a.norm() * A(n + 1 + k).sqrt() / (n + 1)
            w = b.norm() * max(n + 1, n + k) / (n + 1)
            assert u + w < 1
            r = (
                (A.pi() / 2).sqrt()
                * ((u + w) * t.norm() * mu[n + k] + w * p.norm() * mu[n - 1 + k])
                / (1 - u - w)
            )
            v[k] = C(v[k], r) / D ** (k + 1)
        return v

    # Gaussian integrals in units of the density at the first argument.
    def ratio(a, b):
        return ((b - a) * (b + a) / 50).exp()

    def moments(z, w, d0, j=4, n=70):
        # integral on [w,w+d0] normalized to gamma(z), in powers of x-z
        D = w - z
        a = -w * d0 / 25
        b = -d0 * d0 / 25
        t, p = C(1), C(0)
        out = [C(1) / i for i in range(1, j + 2)]
        for i in range(1, n):
            p, t = t, (a * t + b * p) / i
            out = [v + t / (i + q + 1) for q, v in enumerate(out)]
        A0 = a.norm()
        B0 = b.norm()
        assert A0 + B0 < n
        err = ((A0 + B0) * t.norm() + B0 * p.norm()) / (n - A0 - B0)
        v = ratio(w, z)
        return shift(
            [C(m, err / (n + i + 1)) * v * d0 ** (i + 1) for i, m in enumerate(out)], -D, 1
        )

    def shift(M, h, k):
        return [
            sum(comb(i, j) * M[j] * (-h) ** (i - j) for j in range(i + 1)) * k**i
            for i in range(len(M))
        ]

    def dot(q, v):
        return sum(x * y for x, y in zip(q, v))

    def at(q, x):
        y = C(0)
        for v in reversed(q):
            y = y * x + v
        return y

    def R(x):
        return (1 + ((x + A("6.8")) / A("21.2")) ** 2).sqrt() + A("2.244")

    def N(x):
        a = x + R(x) + A("2.244") - A("6.8")
        k = 1 - 1 / A("21.2") ** 2
        return (a + (k + (a / A("21.2")) ** 2).sqrt()) / k + A("6.8")

    def inputs(d, L):
        w = heat(d, L)

        def edge(sign):
            q = [
                sum(comb(i, j) * w[j] * sign**j / 2 ** (i - j) for j in range(i + 1))
                for i in range(6)
            ]
            u = (-sign * L / 2 - d**2 / 8).exp()
            v = [
                u * d**i / factorial(i) * (d**2 * (q[i] - q[i + 1]) - 2 * i * q[i - 1])
                for i in (0, 2, 3)
            ]
            v += [
                u * d**i / factorial(i) * (-(d**2) * (q[i + 1] - q[i + 2]) + 2 * i * q[i])
                for i in (2, 3)
            ]
            t = (-sign * L).exp()
            div = 800
            return v + [(1 + t) / div, -t / div]

        return edge(1), edge(-1)

    def plus(a, b, sign=1):
        return [x + y * sign for x, y in zip(a, b)]

    def conv(a, b):
        t = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                t[i + j] += x * y
        return t

    def vec(u, a, e, chi, b, q, g=0):
        c = [-3 * b * u, 2 * chi, 3 * b]
        return plus([a + e * u * u, -3 * b * u, chi, b, -2 * g], conv(c, c), -q)

    def reference(x):
        """Offset, predictor, overlap coefficients and outward potential."""
        Z = [-N(-x), x]
        for i in range(3):
            Z.append(N(Z[-1]))
        M0 = []
        for z in Z:
            M0.append(plus(moments(z, z, R(z)), moments(z, z, -R(-z)), -1))
        edges = []
        for i in range(4):
            u, v = Z[i : i + 2]
            L = M0[i][0].log() - M0[i + 1][0].log() + (v**2 - u**2) / 50
            edges.append(inputs(v - u, L))
        vplus = 0
        for i in (1, 2, 3, 4):
            z = Z[i]
            m = M0[i]
            h = m[1] / m[0]
            a0, alpha0, beta0 = edges[i - 1][1][:3]
            if i == 4:
                lam = A(".0016") / (A("1.04") + alpha0)
                val = (a0 - A(".16691")) * m[0] + A(".04") * m[2] - lam * (m[2] - m[1] * h)
            else:
                a, alpha, beta = edges[i][0][:3]
                D = A("1.04") + alpha + alpha0
                k = A(".04") / D
                u = (m[2] / m[0] - h**2) * k * k
                if i == 1:
                    outputs = [h, k, u, a, alpha, beta, a0, alpha0, beta0]
                    continue
                terms = plus(
                    vec(u, a, A(".82"), -A("1.64") * u, beta, 1),
                    vec(u, a0, A(".82"), -A("1.64") * u, -beta0, 1),
                )
                terms[2] -= D
                val = dot(shift(m, h, k), terms) + A(".04") * m[2] - A(".16691") * m[0]
            vplus -= val * ratio(z, x + R(x))
        return outputs + [vplus]

    def lift(z):
        """Evaluate the reference once in its one scalar argument."""
        mid = z.c.mid()
        eps = (z - mid).norm()
        with interval(32):
            X, _ = axes()
            fields = reference(mid + eps * X)
        w = (z - mid) / eps
        b = [C(1), w]
        for i in range(2, 33):
            b.append(2 * w * b[-1] - b[-2])
        return [C(dot(f.p.entries(), b), f.r) for f in fields]

    def state(z, p, q):
        a = -R(-z)
        b = R(z)
        left = moments(z, z, a)
        right = moments(z, z, b)
        strip = moments(z, z + b, q - b)
        end = moments(z, z + a, p - a, 1)
        actual = moments(z, z, p)
        ref = [x - y for x, y in zip(right, left)]
        # Center the moments before combining interval endpoints.
        # E = integral[p,q] = integral[0,q] - integral[0,p]
        mass = [r - v for r, v in zip(moments(z, z, q), actual)]
        return ref, strip, end, mass

    def incidence(z, p, q, meta, actual, B, eta, flip):
        """Oriented price, two endpoint slopes and mass derivative of the correction."""
        h, k, u, v, alpha, beta, w, alpha0, beta0, v0 = meta
        if flip:
            h, v, alpha, beta, w, alpha0, beta0 = -h, w, alpha0, beta0, v, alpha, beta
        p0 = vec(u, v, A(".82"), -A("1.64") * u, beta, 1)
        m0 = vec(u, w, A(".82"), -A("1.64") * u, -beta0, 1)
        base = plus(p0, m0)
        base[2] -= A("1.04") + alpha + alpha0
        a, p1, b, dp, db, g, dg = B
        t = p1 - alpha - 2 * eta * u
        delta = plus(vec(u, a, eta, t, b, A(".625"), g), p0, -1)
        deriv = plus(
            [0, -3 * db * u, dp, db, -2 * dg],
            conv([-3 * b * u, 2 * t, 3 * b], [-3 * db * u, 2 * dp, 3 * db]),
            -A("1.25"),
        )
        ref, strip, end, m = actual
        W = shift(m, h, k)

        def cost(mu):
            return dot(shift(mu, h, k), base) + A(".04") * mu[2] - A(".16691") * mu[0]

        price = cost(ref) - v0 * ratio(z - R(-z), z) if flip else v0 * ratio(z + R(z), z)
        price += (
            cost(strip)
            - A(".085") * (strip[1] - R(z) * strip[0])
            + A(".08") * (end[1] + R(-z) * end[0])
            + dot(W, delta)
        )
        gp = A(".08") * (p + R(-z)) - at(delta, k * (p - h))
        gq = (
            A(".04") * q * q
            - A(".16691")
            - A(".085") * (q - R(z))
            + at(plus(base, delta), k * (q - h))
        )
        return price, gp, gq, dot(deriv, W)

    # Reference triples and the two endpoint rates.
    def comparison(lo, hi):
        """Exact costs and their gradients at a reference triple, in the two orientations."""
        X, Y = axes()
        z = (co(lo) + co(hi)) / 2 + (co(hi) - co(lo)) * X / 2
        low = A("5.8") if hi == 0 else A("5.8") + A(".6") * z * (z - 10) / 119
        rad = (A("8.26") - low) / 2
        dc = A("8.26") - rad
        d = dc + rad * Y
        y = z + d
        mid = z + d / 2
        e = d - R(z) - R(-y)
        p = -R(-z)
        s = -R(y)
        q = R(z) + e / 2
        left = lift(-z if hi <= 0 else z)
        v = lift(y)

        def evaluate(q):
            m1 = state(z, p, q)
            m2 = state(-y, s, d - q)
            m = m1[-1][0]
            n = m2[-1][0]
            L = m.log() - n.log() + d * mid / 25
            f, b = inputs(d, L)
            eta = A(".74") + A(".05") * (d - A("6.59")) ** 2
            f1, g1, g2, l1 = incidence(z, p, q, left, m1, f, eta, hi <= 0)
            f2, g3, g4, l2 = incidence(-y, s, d - q, v, m2, b, eta, True)
            c = ratio(z, mid)
            r = ratio(y, mid)
            cost = c * f1 + r * f2
            t = l1 * c - l2 * r
            c1 = t / (m * c)
            c2 = t / (n * r)
            g1 -= c1
            g3 = -g3 - c2
            g2 += -g4 + c1 + c2
            return cost, g1, g2, g3

        slope = evaluate(q)[2]
        # A polynomial witness is enough at the first step. All costs and slopes
        # at the updated reference are subsequently enclosed, with full errors.
        slope = C(M([[v.mid() for v in row] for row in slope.p.tolist()]))
        origin = q
        lam = A(".04")
        t = (N(z) - z - dc) / rad
        # A final group that follows z <= 0 costs enough in spacing alone.
        rates = (0,) if hi == 0 else (0, A(".014"))
        for rate in rates:
            q = origin - A("2.25") * (slope - rate)
            cost, g1, g2, g3 = evaluate(q)
            q0 = z + q
            p0 = z + p
            s0 = y + A("2.16")
            Aterm = moments(mid, q0, d - A("3.18") - q, 0)[0]
            for w, ell, r in [
                (-p, "1.9", "4.4"),
                (-s, "2.16", "4.81"),
                (q, "1.9", "4.81"),
                (d - q, "1.9", "4.81"),
                (q - d / 2, "-.6", ".6"),
                (z + q, "-.96", "21.81"),
            ]:
                (w - A(ell)).positive("switch lower")
                (A(r) - w).positive("switch upper")

            # The bound on the density integral retains the sign of x*g.
            def debit(x, g, k):
                h = k - x * g / 75
                h.positive("positive denominator")
                return ratio(x, mid) * g * g / (2 * h)

            cost -= debit(p0, g1, A(".015")) + ratio(s0, mid) * g3 * g3 / A(".03")
            h = cost + rate * Aterm - debit(q0, g2 - rate, lam)
            certify(h, t, bool(rate), rad, z)

    def divide(rows, t):
        """Divide a Chebyshev polynomial in Y by Y-t(X)."""
        n = len(rows) - 1
        b = [C(0) for _ in range(n + 2)]
        for i in range(n, 1, -1):
            b[i - 1] = 2 * rows[i] + 2 * t * b[i] - b[i + 1]
        b[0] = rows[1] + t * b[1] - b[2] / 2
        return rows[0] + t * b[0] - b[1] / 2, b[:n]

    def certify(h, t, charged, rad, z):
        """Bound the cubic remainder in spacing, then test functions of X only."""
        err = (h.r + sum(v.rad() for v in h.p.entries())).upper()
        with interval(NX):

            def univariate(f):
                return C(M([f.p.tolist()[0]]), f.r) if isinstance(f, C) else C(f)

            root = univariate(t)
            width = univariate(rad)
            v = univariate(z) / 17
            rows = [C(M([[v.mid() for v in row]])) for row in h.p.tolist()]
            a, rows = divide(rows, root)
            b, rows = divide(rows, root)
            c, q = divide(rows, root)
            a -= err + A("15e-6") * (1 - v**4)
            c -= (A(".068") + A(".026") * (1 - v**2) ** 3) * width**2
            base = a.positive("contact")
            # Keep the first three nonconstant modes pointwise in X.
            alt = [(-1) ** j * q[j] for j in (1, 2, 3)]
            for p in alt:
                p.positive("alternating coefficient")
            spread = sum(alt) + sum(p.norm() for p in q[4:])
            for sign in (-1, 1):
                length = 1 - sign * root
                length.positive("length")
                u = a + sign * b * length
                v2 = u + c * length**2
                disc = (4 * a * v2 - u * u).positive("quadratic discriminant")
                end = (v2 + length**3 * (sign * q[0] - spread)).positive("cubic endpoint")
                key = (NX, bool(charged), sign)
                # Strict lower bounds in the S5.6 table. Never compare rounded displays.
                targets = {
                    (15, False, -1): ("1.25e-6", "4.54e-8", "0.0321"),
                    (15, False, 1): ("1.25e-6", "1.39e-7", "0.0461"),
                    (23, False, -1): ("6.69e-7", "6.56e-7", "0.0112"),
                    (23, False, 1): ("6.69e-7", "3.74e-8", "0.0173"),
                    (23, True, -1): ("3.57e-4", "1.20e-5", "0.000912"),
                    (23, True, 1): ("3.57e-4", "8.99e-5", "0.0284"),
                }
                for name, val, threshold in zip(
                    ("b_0", "4b_0 V-U^2", "endpoint"), (base, disc, end), targets[key]
                ):
                    rate = "0.014" if charged else "0"
                    report("S5.6", f"theta={rate}, s={sign:+d}  {name}", val, ">", threshold)

    def verify():
        nonlocal NX, NY
        if not __debug__ or flint.__version__ != "0.9.0":
            raise RuntimeError("Use python-flint 0.9.0 with assertions enabled.")
        with ctx.workprec(224):
            for lo, hi, NX, NY in [("-3.75", 0, 15, 15), (0, 17, 23, 21)]:
                print(f"  S5.6  z in [{lo}, {hi}], degrees ({NX},{NY})", flush=True)
                comparison(lo, hi)
        assert Fraction(".068") + Fraction(".026") * (
            1 - (Fraction("3.75") / 17) ** 2
        ) ** 3 > Fraction(".09")
        # Cost of the terminal hinge for a nonpositive inner mean.
        assert Fraction(".026") * (1 - (Fraction(".26") / 17) ** 2) ** 3 > Fraction(".0259")
        assert Fraction(".0039") * (Fraction("7.30") - Fraction("6.5385")) ** 2 > Fraction(
            ".014"
        ) * Fraction(".13")
        floor = (
            Fraction(".16691")
            - 2 * Fraction("1.46e-6")
            + Fraction("15e-6") * (1 - (Fraction("6.59") / 17) ** 4) * Fraction(".138")
        )
        assert floor > Fraction(".1669091")

    verify()


def check_gain():
    """Short-spacing exclusions and the three-pair gain in Sections S5.6–S5.7 and E.7."""
    from flint import arb as A

    assert __debug__

    def gamma(t):
        return (-t * t / 50).exp() / (A.pi() * 50).sqrt()

    def bar(t):
        return (t / A(50).sqrt()).erfc() / 2

    def R(t):
        return A("2.244") + (1 + ((t + A("6.8")) / A("21.2")) ** 2).sqrt()

    def Q(z, d):
        return R(z) + R(-z - d) - d

    def mu(z):
        return A(".068") + A(".026") * (1 - (z / 17) ** 2) ** 3

    def sigma(z):
        return 15 * (1 - (z / 17) ** 4)

    def U(x):
        return (x - 1) * (-x / 2).exp()

    def row(name, x):
        value = name.split()[-1]
        if name.startswith("spacing"):
            report("S5.6" if value == "6.512" else "S5.7", name, x, "<", 0)
        if name.startswith("quartic left"):
            report("S5.6", name, x, ">", "54" if value == "3.2" else "16.27")
        if name.startswith("quartic right"):
            report("S5.6", name, x, "<", "31" if value == "3.2" else "16.20")
        if name.startswith("incident"):
            report("S5.7", name + " (millionths)", x, ">", "15.231")
        if name.startswith("three densities"):
            report("S5.7", name, x, ">", "0.138")
        if name in ("action", "middle", "RMS"):
            report(
                "S5.7", name, x, "<", {"action": "0.00451", "middle": "0.165", "RMS": "0.040"}[name]
            )

    roots = [
        ("0", "6.5385"),
        ("-3.75", "6.5385"),
        ("0", "6.620"),
        ("3.75", "6.620"),
        ("2.71", "6.74"),
        ("6.59", "6.74"),
    ]
    d = A("6.512")
    assert Q(-d / 2, d) > 0
    assert mu(A("3.75")) > A(".09038")
    assert sigma(A("6.59")) > A("14.66")
    assert A(".036") * max(A("4.4") + A(".14") * A("3.75"), A("3.8") + A(".14") * 12) < A(".198")
    assert A(".036") * (A("4.81") + A(".14") * A("18.4")) < A(".266")
    assert A(".0135") * A(".01") * (A(".198") ** 2 + A(".266") ** 2) < A("15e-6")
    assert 68000 * gamma(A("3.2")) * A(".112") ** 2 > A("30.231")
    for t0, l0, r0 in [("3.2", "54", "31"), ("15.2", "16.27", "16.20")]:
        t = A(t0)
        B = 2 * (1 + ((t + A(".056")) / A("21.2")) ** 2).sqrt() - A("1.912")
        left = 68000 * gamma(t) * B**2
        right = A("15.231") + 15 * bar(t - A("7.6"))
        row("quartic left at " + t0, left)
        row("quartic right at " + t0, right)
        assert left > A(l0) > A(r0) > right
    heading("S5.7   Three consecutive pairs and stability (Section E.7)")
    for x0, d0 in roots:
        x, d = map(A, (x0, d0))
        assert Q(x, d) < 0
        row("spacing-root " + x0 + " " + d0, Q(x, d))
    for z0, d0, cut0 in [("0", "6.59", "6.5385"), ("3.75", "6.7", "6.62"), ("0", "6.46", "6.512")]:
        z, d, cut = map(A, (z0, d0, cut0))
        v = A(".09") * gamma(z + d / 2) * (d - cut) ** 2
        assert v > A("15.231e-6")
        row("incident exclusion " + d0, v * 10**6)
    assert A(".068") * gamma(A("10.72")) * (7 - A("6.74")) ** 2 > A("15.231e-6")
    for x0, y0 in [("3", ".447"), (".435", "-.454"), ("2.017", ".372"), (".109", "-.843")]:
        assert U(A(x0)) < A(y0)
    for c0, b0 in [("3.295", "0"), ("3.23", "3.75")]:
        c, b = map(A, (c0, b0))
        v = gamma(A("3.35") + b) + gamma(c - b) + gamma(A("10.09") - b)
        assert v > A(".138")
        row("three densities " + b0, v)
    floor = A(".16691") - 2 * A("1.46e-6") + A("14.66e-6") * A(".138")
    assert floor > A(".1669091")
    gap = A("1.3211e-5")
    assert A(UPPER) - A(".1669091") < gap
    for key, v, limit in [
        ("action", (gap / A(".65")).sqrt(), ".00451"),
        ("middle", (2 * gap / A(".04") / gamma(A("7.70"))).sqrt(), ".165"),
        ("RMS", (1 + 1 / A("21.2")) * (gap / A(".068") / A(".138")).sqrt(), ".040"),
    ]:
        row(key, v)
        assert v < A(limit)

    report("S5.7", "constant term per pair (millionths)", sigma(A("6.59")), ">", "14.66")
    report("S5.7", "three-pair contribution", F(".00001466") * F(".138"), ">", "0.00000202")
    initial = F("0.16691") - 2 * F("0.00000146")
    report("S5.7", "Section 6.5 after two terminal allowances", initial, "==", "0.16690708")
    lower = initial + F("0.00000202")
    report("S5.7", "certified lower bound", lower, "==", "0.1669091")
    report("S5.7", "remaining gap", F(UPPER) - lower, "<", "0.000013211")


# Routines are defined in document order. Some tests use one shared calculation:
# the path sweep supplies both the path costs and the S3.4 spacing inequalities.
PARTS = (
    ("S1", "Gaussian risk bounds", (check_s1,)),
    ("S2", "Feasible policy and its cost", (check_s2,)),
    ("S3.1", "Local risk and weighted translation", (check_s31,)),
    (
        "S3.2",
        "Integer bounds, Bellman minima, spacing and crossings (S3.2–S3.4)",
        (check_s323, check_crossings),
    ),
    ("S4", "Continuation of the central branches", (check_s4,)),
    ("S5.1", "Spacing of group means and the cost of refitting", (check_spacing, check_refit)),
    ("S5.2", "Risk coefficients of a Gaussian pair", (check_risk,)),
    ("S5.3", "Reference groups and the last switch (S5.3–S5.4)", (check_s534,)),
    ("S5.5", "Curvature in three switch locations", (check_predictor_moment, check_curvature)),
    ("S5.6", "Reference switches and the spacing gain", (check_s56, check_gain)),
)


def main():
    global DETAILS
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "section",
        nargs="?",
        type=str.upper,
        default="ALL",
        choices=[
            "ALL",
            "S1",
            "S2",
            "S3",
            "S4",
            "S5",
            "S3.1",
            "S3.2",
            "S3.3",
            "S3.4",
            "S5.1",
            "S5.2",
            "S5.3",
            "S5.4",
            "S5.5",
            "S5.6",
            "S5.7",
        ],
    )
    parser.add_argument(
        "--details", action="store_true", help="show the intermediate endpoint comparisons as well"
    )
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled. Remove -O and PYTHONOPTIMIZE.")
    if flint.__version__ != "0.9.0":
        raise SystemExit("Use python-flint==0.9.0.")
    DETAILS = args.details
    choice = {"S3.3": "S3.2", "S3.4": "S3.2", "S5.4": "S5.3"}.get(args.section, args.section)
    print("Witsenhausen's counterexample   |   Supplementary calculations")
    print("Each target is checked before rounding. Use --details for intermediate tests.")
    print("The reductions to these numerical tests are proved in the paper and supplement.")
    # The short-spacing arithmetic used in S5.7 also supplies the last
    # four scalar checks in S5.6. The full run evaluates these only once.
    parts = PARTS if choice != "S5.7" else (
        ("S5.7", "Short spacings and the three-pair bound", (check_gain,)),
    )
    for tag, title, procedures in parts:
        if choice not in ("ALL", tag, tag.split(".")[0]):
            continue
        heading(f"{tag}   {title}")
        COUNTS.clear()
        for procedure in procedures:
            with ctx.workprec(224):
                procedure()
        print("  PASS   " + "   ".join(f"{s} ({n})" for s, n in COUNTS.items()), flush=True)
    if choice == "ALL":
        heading("Theorem A   Combining the comparisons")
        print("  0.16691 - 2(0.00000146) + 0.00000202 = 0.1669091")
        print(f"  0.1669091 <= J_* <= J(A,g_A) < {UPPER}")
        print("PASS   All sections completed.")
    else:
        print(
            "PASS   Selected calculations only. Reproduce Theorem A by running without a section argument."
        )


if __name__ == "__main__":
    main()
