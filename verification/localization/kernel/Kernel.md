# L63 from the full posterior to the physical equations

This is a local implication for revision 3479729. It assumes the incoming measured geometry of Supplement L §1.2, including the short-wing modification of Localization §2 when applicable. It does not assume that either terminal measurement ends at a switch. The source is Gaussian in the integration coordinate $X$, with contact state $\chi(X)$ for an increasing change of state equal to the identity for $|X|\ge31.66$, where $\|\chi-\mathrm{id}\|_\infty\le\delta=10^{-11}$. The identity map is included. Use the same convention after reflection. Assume an ordered finite-cost sender and its full fitted posterior. Almost every sender action and the one-sided traces must minimize the frozen cost at their contact states, including on the unmeasured tails. For the suffix sender bound it suffices there to use stationarity and comparison to the last fixed point.

Use $a=.04,\ c=2a$. Work outward on either wing. There are at most nine measured groups, with the middle one shared. In each extreme group retain every action past the measured endpoint as an attached ordered ray. Write $q(x)=\Pr(X>x)$ for $X\sim N(0,25)$. Compact masses $m_i$, action means $u_i$, diameters $\le .364$, and source distances $g_i,w_i$ to left and right endpoints use only the measured part. The $g_i,w_i$ use Gaussian coordinates. Write $t_i=u_i+d_i/2+k_i$, $d_i=u_{i+1}-u_i$ and $\ell_i=\log(m_i/m_{i+1})$. The source moment and branch estimates supply variance $\le .01$, at most $.005$ for both labels of the last pair and $.003008$ at the last label. They also supply the moment caps in physical/entry.py.

## 1. Why two draws suffice

With noise density $\phi$, let $g(y)$ be the fitted report and $W$ a draw from its posterior at $y$. Gaussian integration by parts and $g'=\operatorname{Var}(W\mid y)$ give
\[
 e(s)=\int \phi(y-s)\mathbb E[(W-s)(W-y)\mid y]\,dy .
\]
Indeed the conditional integrand is $(g-s)^2+g'-(g-s)(y-s)$. A fixed positive compact mass bounds the posterior second moment about $y$ by a quadratic in $y$, by the relative entropy inequality. Thus differentiation at fixed report is valid. For the first derivative drop $y-s$, which integrates to zero. The remaining kernel
\[
 K(s,W,y)=(W-s)\{(y-s)(W-y)-1\}
\]
is antisymmetric. Under the full law, given $y$, $s$ and $W$ are iid posterior draws. The marginal residuals have Gaussian moments, so even the absolute cubic kernel is integrable. The full integrated force vanishes and only pairs across a cut survive in a cumulative force.

At each cut use just the two adjacent labels, including any ray, and their fitted pair report. Let $H_i$ be the integrated pair derivative on the inner label divided by $m_{i+1}$. Let $L_i,R_i$ be the increases in error at the inner and outer compact means over their respective **separate** fitted labels with the same attachments. Write $v_i$ for the separate error. For the point pair of masses $e^\ell,1$ let $f$ be its total risk and $F=-f_d$. The three multiplicative corrections are defined by
\[
 H_i=\tau_i F,\qquad L_i=\lambda_i e^{-\ell}f_\ell,\qquad
 R_i=\eta_i(f-f_\ell).
\]
The normalization, compact corrections and signed derivatives are proved in Estimates.md. The outward compact-only bounds from 114 coarse rectangles are

| edge | $\tau$ | $\lambda$ | $\eta$ |
|---|---|---|---|
|0|[.984,1.057]|[.942,1.051]|[.949,1.054]|
|1|[.980,1.065]|[.923,1.053]|[.953,1.066]|
|2|[.980,1.046]|[.942,1.037]|[.969,1.047]|
|3|[.981,1.039]|[.947,1.031]|[.976,1.039]|

Use edges 0,1,3 on the shorter wing. Positive last-edge multipliers including the attachments fit $[.87,1.16],[.87,1.11],[.94,1.08]$. The pair correction, separate terminal error and outgoing sender term are three distinct quantities.

## 2. Omitted interactions

For densities $p_j$ including rays and $p=\sum p_j$, subtraction of the pair denominator leaves one term per further label of weight $p_i p_j p_k/((p_i+p_j)p)$. For the sorted triple $a<b<c$ this is $\le p_a p_c/p_b$. A nonadjacent term has the same bound with any intermediate $b$. At a site multiply by the compact test mass first and use $m_i\phi(y-u_i)/p_i(y)\le e^{.005}$. The site difference from its own error uses $\sum_{j\ne i}(p_j/p)(Z_j-Z_i)$ for the conditional kernel means $Z_j$.

For extreme draws $s,t$ set $A=u_b-s,\ B=t-u_b,\ D=A+B$. Jensen on $p_b$ costs another $e^{.005}$. The identity
\[
 \phi(y-s)\phi(y-t)/\phi(y-u_b)=e^{-AB}\phi(y-s-B)
\]
gives $y=s+B+Z$ under the new Gaussian. With $g=4.92$ from support gaps, or $g=6.07-.364=5.706$ after proving the mean gaps, $A\ge g(b-a), B\ge g(c-b)$. Only one radius is lost on either side, even for rays. The force kernel and site difference are bounded by $D((D+|Z|)^2+1)$ and $2(D+.364)(D+|Z|)$. Their Gaussian averages are at most $(D+1)^3$ and $(D+1)^3/5$ since $D\ge9.84$.

The two Jensen factors and both possible ray factors cost at most $1.006^2(1.028)^2<1.08$. For span $n=c-a$, the mass ratio $m_a m_c/(m_b m_i)$ uses the normalization label $i$ between the extremes. It is at most $\exp(8.518n)$ by matching the ordered indices. For $n=2$ it is at most $\exp(5.765)$ since an inward step from an intermediate group cannot be the last edge, and if both steps are outward the two first log ratios are at least $-.554$. Audit.py also maximizes the exact linear form in all log ratios for both chains. Thus put
\[
 B_n=1.08(gn+1)^3\exp(L_n-g^2(n-1)),\qquad
 L_2=5.765,\quad L_n=8.518n\ (n\ge3).
\]
The exponential dominates the power separately in each distance. The bound decreases for $n\ge3$, even after increasing the power to eight. Per cut there are at most four span-two terms and 26 terms overall. Per site the counts are six and 22. The cumulative and site errors are at most $4B_2+26B_3$ and $(6B_2+22B_3)/5$, respectively.

| $g$ | cumulative upper | site upper |
|---|---|---|
|4.92|$6.689\,10^{-5}$|$1.837\,10^{-5}$|
|5.706|$1.909\,10^{-8}$|$5.727\,10^{-9}$|

For $e^{(j)}/(j-1)!$, $2\le j\le6$, the site kernel before division is $\mathrm{He}_j(x)W(W-x)-j\mathrm{He}_{j-1}(x)(W-x)$ in test-centered coordinates. With $U=D+1+|Z|\ge12$ each absolute Hermite polynomial is bounded by $U^j e^{j(j-1)/(2U^2)}$. Hence the difference costs at most $2.7 U^{j+2}$, averaging to at most $8.4(D+1)^{j+2}$ by the Gaussian exponential moment. This gives exactly derivatives.far, namely
\[
 \frac{8.4}{(j-1)!}\big[6B_2(2g+1)^{j-1}+22B_3(3g+1)^{j-1}\big].
\]

## 3. Two possible ends and the exact balance

Let $T$ end the last measurement, $l$ be its incoming cut, $z=T-u_n$ and $r=q(T)/(q(l)-q(T))$. Gaussian hazard gives $r<.020$, improved to $.00117$ at an artificial cap. In the latter case $z>4.209$ and all continuation actions are above $u_n$. At a real switch they exceed $u_n+4.60$ since the departing trace exceeds the fixed point $m$ by $4.96$ and $|m-u_n|<.196$. For any current lower bounds on $l,u_n-l,z$, use them separately in $q(l+(u_n-l)+z)/(q(l)-q(l+(u_n-l)+z))$, replacing the last by $4.209$ in the artificial case. The script's additional caps $.00667$ (later $.00445$) and $.028$ are weaker than the initial bounds.

At the last edge add an interval of radius $r$ times each coefficient below to the compact result. For unknown status take the componentwise maximum of the two products with their respective mass bounds. These are the bounds for spacing26.population and measurements.adapt.

| domain | artificial cap | real departure |
|---|---|---|
|$5.27\le d\le9,\ 0\le\ell\le8.7$|$(11.88,5.01,1.89)$|$10^{-6}(47,24,6.9)$|
|$6.6\le d\le8.2,\ 0\le\ell\le8$|$(5.315,3.335,1.673)$|$10^{-8}(12.6,8.69,3.76)$|

The full sender contribution is $T_{\rm out}=cr\,\mathbb E[S-\chi(X)\mid X>T]$. Its mean factor lies in $[-5.60,6.35]$ or $[-.80,6.35]$, respectively. Indeed $\mathbb E[\chi(X)-m\mid X>T]\le4.40+25/(20.90-\delta)+2\delta<5.60$. Order supplies the two lowers. Optimality against $m$ bounds $S-\chi(X)$ by $\sqrt{(\chi(X)-m)^2+4.25}\le \chi(X)-m+.75$. This uses no upper support on the ray.

Write the actual normalized cumulative force as $H_i+\xi_i$. Integrate $e'(S)=c(\chi(X)-S)$ between successive cuts, using the vanishing full integral at the last. Then
\[
 H_i=c(d_i/2-k_i-g_{i+1})+\delta_i+
 \begin{cases}e^{-\ell_{i+1}}H_{i+1}&i+1<n,\\T_{\rm out}&i+1=n,\end{cases}
\]
where $\delta_i=-c\mathbb E_{i+1}(\chi-X)-\xi_i+e^{-\ell_{i+1}}\xi_{i+1}$ with the last term absent at the end. Each successor mass ratio is below one. Also $P_i=e(u_i)=v_i+R_{i-1}+L_i+\epsilon_i$ with $R_{-1}$ the opposite first $L$ and $L_n=0$.

## 4. Endpoint normalization and prices

At a right endpoint $x$ let $Y=x-X,\ Y_*=\chi(x)-\chi(X)$ and $D(v)$ be the trace minus the action $v$ contact-state units inward. Extend $D$ to ten with any slope in the branch bounds $[l_0,L]$. By stationarity the saving $G$ over the group's mean action satisfies
\[
 G/c=\max_{0\le w\le10}\{w\mathbb E D(Y_*)-\int_0^w D(v)\,dv\}.
\]
In fact the maximizer solves $D(w)=\mathbb E D(Y_*)$. Replacing $Y_*$ by $Y$ costs at most $\kappa=20cL\delta<7\,10^{-13}$ in $G$. For $Y$ under the conditional Gaussian law with mean $h$, survival $Q$ and CDF $F$, the proxy objective integrates $D'$ against $wQ(v)-(w-v)_+$. Decreasing residual life gives $hF(b)\le\int_0^bQ$. At $w=h$ the kernel is nonnegative with integral $h^2/2$. For $w>h$ the negative part has integral $\int_0^w(wF(v)-v)_+dv$ with derivative at most $\int_0^b F\le b-hF(b)\le w-h$ at the last root $b=wF(b)$. Thus its positive part always integrates to at most $h^2/2$. The same proof applies on reflection. The survival $Q$ is log concave, since $Q$ divided by the conditional density is an integral of decreasing density ratios over a shrinking interval. Hence $Q(b+t)\le Q(b)Q(t)$, giving the claimed residual-life inequality by integration.

Consequently $|G-a\sigma h^2|\le\kappa$ for some $\sigma\in[l_0,L]$. The Gaussian log density has slope bounded by $1.5$ in modulus on the measured intervals, so $Y$ dominates an exponential of rate $1.5$ truncated to $[0,4.75]$, whose mean exceeds $.66$. Since both $h$ and $h_*=\mathbb E Y_*$ exceed $.5$ and $|h-h_*|\le2\delta$, the trace quotient $G/(ah_*^2)$ is within $10^{-10}$ of this $\sigma$. At the terminal group take the exact $\sigma=G/(ah^2)$ since the slope is below $.04240$ and the solver permits $.04330$. No residual-life assumption on the displaced source is needed.

Equality at the switch gives
\[
 cd_i k_i=P_{i+1}-P_i+a(\sigma_i^+ w_i^2-\sigma_{i+1}^-g_{i+1}^2)+r_i,\qquad
 |r_i|\le c(8.98)\delta+2\kappa<9\,10^{-12}.
\]
Use $\widetilde P_i=P_i+10^{-10}+\sum_{j<i}r_j$ on each wing, sharing the middle. This gives the exact solver tie, with $0<\widetilde P_i<.21$. The site and pressure residual allowances are respectively $(.00008,.00018)$ initially and $(10^{-7},2\,10^{-7})$ after proving $d_i>6.07$, including these shifts. Freeze the residuals at the physical solution in any comparison.

For completeness the initial coarse boxes follow directly. At distance $x$ from a branch fixed point, stationarity and the upper slope give $e\le .17+a(.04330)x^2$ and $|x|\le4.61$, leaving more than $2\,10^{-10}$ below $.21$. Positivity of the three multipliers, the point denominators checked on all coarse rectangles and the site equation give $0<L_i,R_i<.211$. The tie gives $|k_i|<.92$ from $.21+.00008+a(.04330)(9.02)^2<c(.92)(4.92)$. The sender bound gives $-.0031<T_{\rm out}<.0144$, and backward induction gives $0<H_i<5$ since $c(4.81+10^{-9})+.0144+.00018+5e^{-.765}<5$.

For the fourth-group price after $T>31.66$ the state there and beyond is unchanged. Use the **true** $P_n$ and exact terminal $\sigma$. Then $N_0=T_{\rm out}+\delta_{n-1}$ obeys $|N_0|<.000087$ once $r<.00017$, and $T-\bar X=z+(H_{n-1}-N_0)/c$ exactly. Thus the endpoint price less $az^2$ is
\[
 C_0=H_{n-1}\rho+v_n+\epsilon_n-a\sigma(z+(H_{n-1}-N_0)/c)^2,\qquad
 \rho=R_{n-1}/H_{n-1}.
\]
The residual in two_boxes.prices is $J_0=C_0-.0185+c(.219)(z-4.1464)$. Its bounds are conditional on the numerical enclosure of $H,\rho,\sigma,v,z$. In particular the refined return inputs cannot be used in the initial test. Both use $\sigma\in[.03112,.03212]$. With $|\epsilon_n|\le10^{-7}$ the verified implications are

| stage | $H$ | $\rho$ | $v_n$ upper | $z$ | $J_0$ enclosure |
|---|---|---|---|---|---|
| initial | [.2152,.2164] | [.3586,.3605] | .00042 | [3.946,4.611] | $[-.001695744,.001561355]$ |
| return | [.2156,.2160] | [.359,.36002] | .00035 | [4.1334,4.1594] | $[-.001254597,.001291207]$ |

Indeed $J_0$ increases in $H$ since $\rho>\sigma(z+(H-N_0)/c)$ and is monotone in each other input except $z$. In $z$ use the endpoints for the lower and complete the square for the upper, with vertex $.219/\sigma-(H-N_0)/c$. This yields $|J_0|<.001696$ initially and $|J_0|<.001292$ on return. Both refer to the true full report.

## Reproduction and scope

Run <code>python3 -B Audit.py PATH_TO_MANUSCRIPT</code> using python-flint 0.9.0. The script verifies the active manifest, polynomial identities of LowDegree.py, pressure and price gradients, counts and constants. It recomputes all four ray bounds with the weaker printed decay, reruns the rational tail certificate, and checks the patched coarse calculation. It does not assert the upstream geometry, the later matrix inclusions or the global localization conclusion. The archived Identity.py cited in Compact.tex is absent from this tree. The older L63/kernel.py tests different code. Audit.py supplies the missing exact algebra check on the active expressions. No change to a bound or solver input was needed.
