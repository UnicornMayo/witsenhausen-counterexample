# First measured input for the ordinary fifth comparison

**Verdict.** The projection in Common moments and the updated paper passage through the first physical moment rectangle pass. This is a conditional implication from the eleven-group retained inequality, its feasible upper, the original central enclosures, and the actual fourth switch and fifth occupation results. I checked the transfer to the physical inputs of the fifth inverse. The separate posterior and inverse calculations, later occupation and outer value estimates lie outside this check.

[Projection check](relocated.py)

## What can be carried from the first comparison

Use the model and notation in ordinary-enclosure, ordinary-finish and transfer. With \(q,\gamma\) the survival and density of \(N(0,25)\), the retained inequality and its own upper allow \(8.5026099\cdot10^{-16}<E=10^{-15}\). For the subsequent radius \(.9\) use the stronger budget **before rounding**. Subtract
\(.16692231009554017380-3.303\cdot10^{-16}\) from \(.16692231009554065026099\).
The difference is \(.80676099\cdot10^{-15}<.81E\). The coarser printed difference above suffices only for the unit budget. Write \(\kappa=7.078\cdot10^{-8},\alpha=.001,\omega=.00025,a=.04,c=.08\). Its sum of squares gives
\[
 \kappa b^2+\sum \alpha a\,d_j f_j^2/\gamma(Q_j)
       +\sum_i\omega n_i\|\xi_i\|_2^2<E ,\qquad b=b_{10}.
\]
Here \(d_j\) is a trial **trace jump**, whereas the phase equation uses the fixed differences \(w_j\) of the neighboring constant coefficients at phase zero. Matching ranks on a trial group of mass \(m_i\) transports \(du\) to \((n_i/m_i)\,du\) in this inequality. The conditional mean of \(\xi_i\) equals the difference of group means and its weight is the actual mass \(n_i\). For groups \(-4,\ldots,4\) the intervention leaves both cuts and all actions unchanged. On 5 the comparison continues an action constantly after 39.50. No transfer here uses its matched error for a true fifth mean.

The bound \(|b|<.000119\) follows first. The middle mass exceeds .49003 by the two cut errors and the central trial interval. For central half-width \(h\) and translation velocity \(v_0\), the conditional density in fixed coordinates \(t\) tilts as \(\exp(-hv_0 b t/25)\). The zero-phase action is odd and has norm at most .118. The derivative of its expectation is bounded by \(.118hv_0/25\) by Cauchy–Schwarz. The nonconstant velocity sum is below .000085 and the constant velocity is unity. Put \(D=.000085+.118hv_0/25\) or use the actual coefficient sums as in the receipt. Thus
\[
 |\beta-b|\le D|b|+\sqrt{E/(\omega n_0)},\qquad
 |\beta|\le\sqrt{E((1+D)^2/\kappa+1/(\omega n_0))}.
\]
With the actual sums these bounds are below \(.000004719,.000120758\) respectively. Both signed central rows can therefore be restricted to \(|\beta|<.000124\).

The eight retained weights are the same in the enlarged comparison. Its data hashes coincide with the archived files used in the script. The negative wing reflects the affine coordinate and reverses phase. The inward four pairs give
\[
 -\Pi_8'\ge2\sum_{j=0}^3w_j Q'_j\inf\gamma(Q_j)>1.00889 .
\]
The omitted terms have magnitude below \(3.987\cdot10^{-11}\) by the original .0227 discrepancy, before any new switch inversion. Hence \(|b_8-b|<3.952\cdot10^{-11}\). On the retained eight components, write \(\Lambda_j=a d_j/\gamma(Q_j)\). Bound \(|(\log\Lambda_j)'|\) by \(|d'_j|/\inf d_j+\sup|Q_j|\,|Q'_j|/25\). In the new weights the rank motion per phase unit has norm at most
\[
 \left(2\sum_{j=0}^3 a\,\sup d_j\,(Q'_j\sup\gamma(Q_j))^2/\inf\gamma(Q_j)\right)^{1/2}<.199 .
\]
The full weighted error norm is below \(1.000008\cdot10^{-6}\). This transfer makes no change in the physical cuts.

## A signed support bound on the original root

Fix a wing. In its outward coordinate let \(\theta=\pm b\), using the reflected sign also for the rank and action errors. Denote the zero-phase fourth mass and mean by \(M_*,\mu_*\). With \(T\) the true exit, and \(f_l,f_r\) the two outward cumulative discrepancies,
\[
 M-M_* = A\theta+f_r-f_l,\qquad
 \mu-\mu_* = B\theta+\bar\xi_4.
\]
Here \(A,B\) are the secant slopes of the trial mass and conditional mean. When \(\theta=0\) use derivatives. The identity for the mean uses equal conditional ranks. In particular there is no rank column in that identity. Put \(D_m=[\log M-\log M_*]/(M-M_*)>0\), with its continuous diagonal value.

The mass derivative is \(Q'_r\gamma(Q_r)-Q'_l\gamma(Q_l)<0\). For a conditional source quantile \(y\) on \([l,r]\) of rank \(p\), the endpoint derivatives are \((1-p)\gamma(l)/\gamma(y)\) and \(p\gamma(r)/\gamma(y)\). Each lies in \([0,1]\) by increasing hazard and its reflection. The normalized argument \(t\) therefore satisfies
\[
 |t'|\le 2(l'+r')/(r-l),
\]
since \(y'\) and the convex combination \((1-t)l'/2+(1+t)r'/2\) both lie in \([0,l'+r']\). Apply \(|P'_k|\le k(k+1)/2\) for the Legendre terms. This gives \(1.11176<B<1.27276\). At zero I independently integrated the Legendre polynomial against the density on \([-1,1]\), expanding the density around the interval midpoint. For midpoint \(y_0\), half-length \(h_0\), \(D_0=y_0h_0/25+h_0^2/50\), the relative-to-midpoint absolute error through degree 76 of the exponential series is bounded by \(e^{D_0}D_0^{77}/77!\).

Write \(Y_*=\mu_*-Q+\zeta,\ b_*=\log(M_*/q(Q))-L_*\) as in L70. Their absolute values are below \(4.886\cdot10^{-10},2.684\cdot10^{-9}\). Put \(R=\sum_{l,r}\sup\gamma(Q_j)/(\alpha a\inf d_j)\). First bound
\[
 |M-M_*|\le\delta=\sqrt{E\{R+(\sum_{l,r}Q'_j\sup\gamma(Q_j))^2/\kappa\}},\quad
 m_-=M_*-\delta>6.68259\cdot10^{-7}.
\]
Thus \(-1.161<D_mA<-1.155\). Applying Cauchy–Schwarz to the same realized sum of squares gives
\[
 |B_0+\lambda Y|\le |b_*+\lambda Y_*|+
 \sqrt{E\left\{R/m_-^2+\lambda^2/(\omega m_-)+(D_mA+\lambda B)^2/\kappa\right\}} .
\]
For fixed physical data the right side is convex in \(\lambda\). Testing just 0 and 1.31 gives a uniform bound **.003931**, or **.003625** using the exact upper allowance. L70's .003948 follows also by dropping the negative cross term. Reflection reverses both phase coefficients. Correlations imposed by the phase equation only restrict the feasible set in this argument. No stochastic independence or covariance sign for random errors is assumed.

## Actual geometry and the incoming price

I checked the central measurements in L63.log and cover62.log separately. The rows differ slightly. Use the signed affine coefficients and their own recorded residuals in each row. Both give inner cuts within .003 of the zero-neighborhood trial and all actions through 4 within .149 of the respective zero-phase constant. The upper fourth displacement from the **physical mean** is recorded as .239204846 and .239211543 on the two L63 wings, with .239215079 the larger of the two older numbers. Thus .239205, mentioned in the L70 board summary, does not follow as a common bound from these rows. Keep **.24**, as used in the proof. Both fourth moment rows satisfy the L70 first-pair bounds.

Here is an order of deductions avoiding use of the new signs. The original entry supplies a true switch at \(T\), fixed point \(n\), stop \(n+3.75<R_0\le n+4.40\), slope bounds \(p=.0177,\ L_s=.03866\), and the .0227 and .0195 errors against the moving trial cut and moving spacing. In the latter keep the term \(.09158\theta\). These give \(|T-Q|<.02285,\ 8.054<d=v-\mu<8.094\). The affine fourth row gives \(Y\in(-.001826,.002333)\). With \(l\) the fourth entrance use \(M=q(l)-q(T)\) to obtain the upper on \(B_0\), using the projection for the lower. Now
\[
 -.002279<B_0<.001834,\quad 4.121<z=T-\mu<4.172.
\]
The incoming fifth deficit \(v-S(T+)\) is at most \(L_s25/T<.0313\). Therefore
\[
 n-v\ge p(d-z-.0313)-.0313>.03688,\qquad
 n-T\le(d-z)/(1-L_s).
\]
This gives \(R_0>39.6652,\ R_0-T<8.533\). It follows that
\[
 N=q(T)-q(R_0)>7.8203\cdot10^{-11},\quad
 r=q(R_0)/N<1.368\cdot10^{-5},\quad
 8.99329<\log(M/N)<9.05723 .
\]
The hazard up to the actual upper \(T\) is below 1.309686. The conditional source excess is between .747 and .749 by subtracting \(r(R_0-T+m_0(R_0)-m_0(T))\) from the infinite-ray mean excess \(m_0(T)\). The hazard bound here is used between \(Q\) and the **physical** \(T\).

For the reflected fifth variable \(V_5=v-S\), support lies in \([-.354,.0313]\). In exponential quantile coordinates of mean one, the slope of \(S\) on the truncated law is bounded by \(b=25L_s/T\). Its centered version is dominated in convex order by \(b\) times the centered exponential, since the quantile difference is decreasing and integrates to zero. Hence the second and fourth moments are at most \(b^2,9b^4\), and the absolute third at most \(3b^3\). Use \((h-V_5)(V_5+h/2)^2\ge0\) at \(h=.0313\) for the upper third moment. The centered first-pair moment box follows.

Finally use the original terminal identities in the measurement proof. The fourth continuation ratio \(\tau=q(T)/M\) is between .0001 and .00017. With \(N_0=c\tau\,\mathrm E[S-X\mid X>T]\pm2\cdot10^{-7}\), ordering after \(T\) gives the lower estimate. Testing action \(\mu\) at each \(x>T\) bounds \(S(x)-x\) above by \(x-\mu+.079/(cz)\). Consequently
\[
 c\tau(d-.0313-z-.749)-2\cdot10^{-7}\le N_0
 \le c\tau(z+.749+.079/(cz))+2\cdot10^{-7}.
\]
Both rows give \( .00002873<N_0<.00005151\). The sign in \(w=z+(H-N_0)/c\) is negative since the incoming adjacent force per unit fourth mass, after including the signed cumulative-to-pair error in \(N_0\), is \(c(\mu-\mathrm E[X\mid l<X<T])+N_0\). Only at this point use separation by eight, justified by \(d-.0313>8\), in the separate-risk lemma. Its bound is below .000018874. For
\[
 J=H\rho+v_0+\epsilon-a\sigma w^2-.01849597+.01752(z-\zeta)
\]
the derivative in \(H\) is \(\rho-\sigma w>0\). Use the lower and upper endpoints for \(H,\rho,N_0,v_0,\epsilon\) in that order, reversing the choice for \(\sigma\). Concavity in \(z\) gives a minimum at an endpoint. For the upper choices the derivative remains positive at the upper endpoint. This gives \(-.001525<J<.001280\) over the four tests, sufficient for the published intervals.

**Reproduction.** The project driver calls the projection script on the two physical exports.
