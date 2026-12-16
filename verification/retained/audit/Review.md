# Independent checks of curvature for thirteen measured groups

Both calculations pass on the included December 14 draft. The conclusion is the curvature
bound on $\mathcal U$ of `Stability.tex`, with the receiver fitted to the measured
population. The two checks share the same panel enclosures. They evaluate the
adjacent terms in different ways.

| Calculation | Centered coefficient upper | Least elimination pivot lower |
|---|---:|---:|
| Tangent charges, separate Hermite expansion | .068664 | .02919212 |
| Actual pair integrands, real lattice | .065341 | .03225578 |

The pivots certify positive definiteness. They give no estimate of the least
eigenvalue. The proof uses $.080$ as the centered coefficient in both matrices.
Neither calculation establishes the inclusion of the physical restrictions in
$\mathcal U$, controls the omitted population or proves global uniqueness.

## Reproduction

Run `python3 -B audit/replay.py` from the package root. The first three tests check the raw Legendre data, geometric inputs and moment estimates. The last two audit the curvature matrix. The recorded output is [Replay.txt](Replay.txt).

The scripts accept the supervisor's descriptor or acquire the candidate runner's
file lock. Run with assertions enabled. The candidate directory must contain
`checks/run.py`, `verification` and `proof`. The checker pins six modules
including `Stability.py` (SHA-256 `125ce4db6a5585b067948f97b2df7cb24a3bf16390573f7c9820e8105192916e`)
and `Uniform.py` (`9aebf020aaea69f6fb8a60a45a3970b4b21e1e130766a97e41349f9c15bcd5bb`).
The original trial data checks remain active. Both scripts run `Stability.test()`
and collect its locals at return. The direct calculation takes the panel masses,
action moment and support bounds, source ratios and mean distances, cuts, centers
and jump floors. It discards every computed pair charge and the candidate matrix.
The tangent calculation retains the candidate mean intervals and energy uppers.
It checks all 72 centered terms and compares all entries of the rebuilt matrix
with the candidate. The old `check.py` and `check_curve.py` concern earlier
snapshots and are unnecessary here.

## Quadratic form and signs

The relevant references inside the candidate are `Stability.tex` (perspective
identity and convex region), `sections/certificates.tex` (transport and adjacent
pair calculations), `sections/comparison.tex` (pair kernel), and
`verification/tex/I67/Separation.tex` and `Matrix.tex` (separation and response).
Use zero phase centers $c_i$, bands of radius $.21$, the stated $.001$ cut
and conditional profile tolerances, and the separate end constraints.

In cumulative ranks and mass times action coordinates, the action velocity
is $h_i=V_i/m_i-\epsilon_iT_i$. The acceleration $-2\epsilon_i h_i$ cancels
the mass derivative terms. The refit subtracts $\|Bh+c_f\|^2$, so the cross
term in the half Hessian is $-2\langle aZ_f+B^*c_f,h\rangle$, with $a=.04$.
Use the separated kernel bound $\mathcal A\ge.615 C$ and reserve
$.001\|h\|^2+.015\|Ch\|^2$, leaving $k=.039$ on means and $k+.60$ on
centered directions. Discard only nonnegative within-panel movement curvature.

Set $d_j^\flat=c_{i+1}-c_i-.42$ at each cut and
$x_j=f_j\sqrt{a d_j^\flat/\gamma(q_j)}$. In code a downward rounding of the
gap floor also suffices. Put $\theta_i=\sqrt{m_i}\epsilon_i$ and
$M_i=\sqrt{m_i}\mathbb E_i Z_f$. The transport identity and panel Dirichlet
test give $7\|CZ_f\|^2\le25|\theta|^2-|M|^2$.
For edge $e=(i,j)$ let $d=\mu_j-\mu_i$,
$u=d/2+\log(m_i/m_j)/d$, $v=d-u$. Then
$y_e=\sqrt{\phi(v)}\theta_j-\sqrt{\phi(u)}\theta_i$.
With $x_{ei}=u,x_{ej}=v$ define

$$
 R_s=aM_s-\sum_{e\ni s}\sqrt{\phi(x_{es})}\,m^*_{es}y_e .
$$

Both incident terms have the same negative sign. The kernel and relative
mass difference reverse together when interchanging the groups. The response
formula at zero reweighting is obtained by differentiating the finite change
in fitted report. This leaves the true covariance $c_f$ of all measured labels.

For $\delta=10^{-6}$, $w=.0002$, $W=1+5(.080)/(2(k+.60))$,
$L=5a^2/(3(k+.60))$, the loss on completing both squares is at most

$$
 W\sum_e z_e y_e^2+
 \left(W\delta+(1+1/w)\delta^2/k\right)|\theta|^2
 +(1+w)|R|^2/k +L(25|\theta|^2-|M|^2)/7 .
$$

The mean error uses one vector norm. The centered Young factors are $5/3,5/2$.
Both scripts form $.975|x|^2+.01\Pi^2$ minus this expression, using only the
ten inner weights in $\Pi$. They round the interval entries outward to
multiples of $2^{-80}$, subtract row sums of radii from the midpoint diagonal
by $2|x_i x_j|\le x_i^2+x_j^2$, then perform exact rational elimination.
Thus $\tfrac12J_I''+.01\Pi^2$ dominates the reserved action terms plus
$.025|x|^2$. Since all gap floors exceed $6.12$, the latter dominates
$.006\sum_j f_j^2/\Gamma_j$ for the cut-box density suprema $\Gamma_j$.

## Remote terms, Hermite series and tangent checks

For a window of $j\ge2$ edges use $s_j=9j+1$ and
$W_j=1.15\exp(-(j-1)6.15(6.15-1.55))$. The two distances to the
intervening mean each pay at least $6.5-.35$ per edge. The first and last
centered radii contribute $.70$ and the two normal eighth norms contribute
less than $3.60$ in the shifted Hermite argument. The three series of I67
therefore use $8.8(j-1)+4.30$ and have ratio below
$2^{10}e^{-6.15(6.15-1.55)}<.001$. The first terms divided by $.999$
give mean, energy and squared Hermite allowances below
$7.74\,10^{-7}$, $2.09\,10^{-7}$ and $.373$. Keep one full unit in the
Hermite bound. The factorial tail from order four has ratio below
$.35(1.2)/\sqrt5<.188$, so its coefficient is below $52$ and $56$ suffices.

The crossing odds bound at radius $.35$ is below $1.195$, allowing $1.21$.
For the two logistic half-lines in `Uniform.isolated` the first checker
expands $1/(1+rz)$ at $z=1/2$, integrating the first twenty geometric
terms. The remainder $[r(1-2z)/(2+r)]^{20}/(1+rz)$ is between zero
and $(r/(2+r))^{20}$ on $[0,1]$. Subtracting the reciprocal permits
dropping this remainder. All 72 bounds are below the corresponding candidate
uppers.

The tangent tilt uses fourth moments, with the fifth-order integral remainder
bounded by the fourth moment times the centered radius and the indicated
Hermite derivative. For observation displacement $h$ the log error is
between zero and $.42^2h^2/8<.025h^2$ off zero, by the tilted variance
bound. The squared density ratio costs at most $.05h^2$ in the exponent,
so the Gaussian precision $.90$ is safe. The two posterior means move the
same way, giving the maximum of the two movement bounds for the gap.
The two signed mean polynomials are $(AP-P')/2$ and $(BP+P')/2$.
At zero reweighting the negative-part correction has coefficient zero.

## Independent evaluation of the original pair integrals

`direct_pairs.py` evaluates every edge separately. In the notation of I67
put $x=u+h$, $y=v-h$, and let $A_k$ be the expectation of
$\mathrm{He}_k(x-V_i)e^{xV_i-V_i^2/2}$ with $V_i=T_i-\mu_i$.
Use $y,-V_j$ for $B_k$. Write $r=e^{-dh}$, $D=B_0+rA_0$,
$p=e^{-uh-h^2/2}/D$, $X=A_1B_2+A_2B_1$, $Y=A_1B_0+A_0B_1$.
The original dimensionless integrands for the two means, energy and six
centered terms are

$$
 \frac{pX}{2D}(rA_0,B_0),\qquad pr(Y/D)^2,\qquad
 p\big(B_0\mathrm{He}_k(x)^2,A_0\mathrm{He}_k(y)^2\big),\quad k=2,3,4 .
$$

Reflect both actions for negative $h$, reversing odd moments, and count zero
once. After integration multiply the centered terms by the corresponding
$\phi(u)$ or $\phi(v)$ and the squared distance bound to the other group.
At each real node expand in the unknown action through degree four. The error
for $A_k$ is at most
$m_{i4}H_i e^{|x|H_i}\sup_{|z-x|\le H_i}|\mathrm{He}_{k+5}(z)|/120$.
Also use $A_0\ge e^{-v_i/2}$ with variance $v_i$, and likewise for $B_0$.

The lattice error applies to the analytic integrands before these interval
evaluations. For $|\Im h|\le1/4$ let $P,Q$ be the sums of absolute likelihoods
in the two groups, divided by $m_i\phi(u)$. Rotate phases about the combined
support midpoint. The scaled denominator has modulus at least $(P+Q)/3$
since $\cos((8.8+.70)/8)>1/3$. With $t=|\Re h|$, $T=8+t$, Hermite factors
of order $k\le4$ have modulus at most $T^k$ by the complex normal moment
formula and $5.85+.35+.25+3^{1/4}<8$. The farther group gives
$\min(P,Q)\le e^{1/32+.35(5.85)-1.45t-t^2/2}$.
After division the mean, energy and centered factors multiplying this minimum
are bounded by $9T^3$, $108T^2$ and $3e^{.0025}T^8$. The last uses Jensen
for the nominal density on the real axis and the common complex modulus factor.
Since $T^8\le8^8e^t$, a common envelope is $30\cdot8^8 e^{-t^2/2}$.

Periodize with step $1/25$ and shift the nonconstant Fourier integrals to the
strip boundaries. Bound the omitted real nodes beyond $9$ by decreasing
integrals. With $\bar\Phi$ standard normal survival, the error at nodes
$h=j/25,\ |j|\le225$ is bounded by

$$
 60\cdot8^8\sqrt{2\pi}
 \left[(e^{2\pi25/4}-1)^{-1}+\bar\Phi(9)\right]<2.254\,10^{-8}.
$$

The checker adds $3\,10^{-8}$ on each dimensionless integral. Both integrated
means exceed $6.55$ and every energy exceeds $2.534$ before density scaling.
These signs are integrated statements. The pointwise signed kernels can be negative.
