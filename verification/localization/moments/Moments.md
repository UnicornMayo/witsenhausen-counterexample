# From the measured wings to the 61 local profile bounds

This note covers the initial boxes, scalar tests and local moments used by G.1. It supplements the common-mass secant argument. All references below are relative to the manuscript root. Write **L** for `verification/tex/L63`, **P** for `verification/entry/L63/physical`, **B** for `checks/two_boxes.py` and **C** for `verification/Compact.tex`.

**Claim.** Suppose a single physical contact law has the incoming branches and gaps of H63, including H63's implication for extension of the short chain. Use the full fitted report for that same law. Assume the pair, ray, remote and derivative estimates of L and C as specified below. Then the initial boxes contain the physical quantities, and each local profile, trace and moment intersection preserves them, provided the intervening joint comparisons enclose the same cuts and means. Neither a convergence assertion nor a previous numerical cover of the middle mean is needed.

In G.1 the contact state is exactly the source. The active program also allows an increasing homeomorphism \(\chi\) with \(|\chi(x)-x|\le\delta=10^{-11}\), equal to the identity outside \([-31.5-\delta,31.5+\delta]\). In this case assume the same incoming statements in contact coordinates as in `Supported.tex`, “The two wings under a bounded change of state.” Below, \(X\sim N(0,25)\) is the Gaussian rank coordinate, \(S=S_*(\chi(X))\), \(a=.04,\ c=2a\), \(q(x)=\Pr(X>x)\) and \(\gamma,\Gamma\) are the density and distribution function of \(X\). Take \(\chi(x)=x\) for G.1. On reflection use \(-\chi(-x)\). Probabilities, moments of \(X\) and log mass ratios always use Gaussian cuts. Derivatives of \(S_*\) always use the contact state.

## 1. Starting coordinates

Use the nearest fixed point with two centers in the window and the middle one with three. Initially reflect so this point is nonnegative. If \(\beta\) is the mean action of its entire group, the two outward central means are \(+\beta,-\beta\). Set \(u=u_i,\ v=u_{i+1},\ d=v-u,\ r=t-u,\ b=v-t,\ k=t-(u+v)/2\). Here \(t=t_i\) separates successive groups. The code uses `.c` for the array of \(b\)'s. The reflected wing has four edges. The first wing has four or three.

The following are the geometric hypotheses from H63, recorded in `proof/Ordinary-lower/H63/Inputs.md` and checked arithmetically in `verification/entry/H63/early63/geometry.py`. Call the middle center \(O\), the first neighbor inside the window \(J\), and successive centers beyond the window \(M,N,P_*\). In outward contact coordinates take
\[
 O\in[-3.50,3.50],\quad J\in[2.85,7.50],\quad
 M\in[7.50,15.20],\quad N-M\in[5.10,8.06],\quad
 P_*-N\in[5.45,8.60].
\]
For a short wing replace \(J,M\) by just \(M_s\in[7.50,10.85]\), using \(M_s\) for \(M\) in the following edge to \(N\). The first spacing of centers is in \([6.02,7.35]\) in both cases and \(M-J\in[5.70,7.70]\) when present. Both distances to the first cut are in \([2.54,4.04]\), and both at \(J,M\) are in \([2.38,4.19]\). At \(M,N\) the distances are in \([2.75,4.15],[2.08,4.36]\). At \(N,P_*\) they are in \([2.75,4.40],[2.28,4.61]\). The terminal ends \(T_*\) satisfy \(2.85\le T_*-P_*\le4.40\). Equality of the cap and a switch is a real departure. At a censored end \(P_*>23.26\) and \(T_*-P_*=4.40\).

The branches through these fixed points are increasing and continuous to their one-sided limits. The nonterminal slope is at most .039675 and distance to the fixed point at most 4.40. At a real end the terminal slope is at most .039609, the action width at most .357 and the next action exceeds \(P_*+4.96\). At a censored end the slope is at most .04060 and the width at most .363501. Keep this last width assumption explicitly, since multiplying the terminal length cap by the slope cap need not give .364. All fixed-point risks are at most .17.

A conditional mean lies in its branch image. Multiplying the greatest distance to each center by the applicable slope gives radii
\[
 (.161,.167,.167,.175,.196)\quad\text{for }(O,J,M,N,P_*).
\]
Use .167 for \(M_s\). The selected fixed point lies in \([0,1.48]\) or \([.15,3.50]\) before reflection of a negative mean, giving \(\beta\in[-.162,1.65]\) or \([-.012,3.67]\). For an edge, add the first center to its outgoing distance to bound the contact cut. Enlarge the spacing by both radii and each endpoint distance by the corresponding radius. Use also the successive action gaps \(4.92\), and \(5.27\) at the last pair. This gives the following closed enclosures before conversion of the cuts.

| Row | \(t\) | \(d\) | \(r\) | \(b\) | \(v\) | \(\ell\) |
|---|---|---|---|---|---|---|
| 0 | [−.96,7.54] | [5.69,7.68] | [2.37,4.21] | [2.37,4.21] | [2.68,11.02] | [−.554,2.202] |
| 1 | [5.20,15] | [4.92,8.42] | [2.21,4.36] | [1.90,4.54] | [7.32,19.09] | [.765,4.384] |
| 2 | [10.25,19.35] | [4.92,8.42] | [2.58,4.32] | [1.90,4.54] | [12.42,23.44] | [1.747,5.765] |
| 3 | [15.35,27.66] | [5.27,8.98] | [2.57,4.58] | [2.08,4.81] | [17.85,32.06] | [2.70,8.518] |

Use rows 0,1,2,3 or 0,1,3. The second edge on the short wing is \(M_s,N\), covered by row 1 since \(N\le18.91\). The first \(v\) is at most 7.68 on an original long wing and at least 7.32 on the short wing. In particular \(d_0\le7.35+.161+.167<7.68\) even on the latter.

Only \(t,r,b\) and \(T\in[20.90,36.26]\) need the program's outward enlargement \(10^{-10}\) at both ends. Contact lengths \([4.76,8.76]\) and \([5.13,9.01]\) give Gaussian lengths \([4.75,8.77]\) and \([5.12,9.02]\). For inner and outer lengths \(M,N\),
\[
 \ell=\log\frac{q(t-M)-q(t)}{q(t)-q(t+N)}
\]
increases in \(t,M\) and decreases in \(N\). Translation of the pair tilts by a decreasing exponential, proving the first sign. The column for \(\ell\) uses these corners, with \(10^{-9}\) additional guard on the displayed cut ranges. The smallest possible nonterminal and terminal masses exceed .00005 and \(8\cdot10^{-9}\), respectively, by the shortest lengths and farthest midpoints. The terminal distance \(\alpha=T-\mu\) from the measured mean satisfies \(2.65<\alpha<4.61\), and in the censored case \(\alpha\ge4.40(1-.04060)-\delta>4.209\). A real departure has outgoing action \(>\mu+4.60\).

## 2. Curvature and the slope bounds

Let \(G\) be the full posterior mean and \(e(s)=\mathbb E(s-G(s+Z))^2\) for independent standard normal \(Z\). Stationarity gives \(e'(S_*(x))=c(x-S_*(x))\). On a branch through \(m\) with upper slope \(L\), integrating against \(dS_*\) gives \(e(S_*(x))\le .17+aL(x-m)^2\). This gives \(e(u)<.21\) also at each action mean \(u\), which is attained by continuity. Off the terminals take \(E=.17+a(.039675)(4.40)^2\). Width is below .348 there.

For a nonterminal action \(s\), \(f(z)=G(s+z)-s\) is increasing since \(G'\) is the posterior variance. Hence \(|f(0)|\le\sqrt{2E}<B_0=.635\). The posterior expected squared distance to \(s+z\) is at most minus twice the log of the likelihood relative to its peak, by nonnegativity of relative entropy. Retaining the mass .00005 within .348 gives, for \(t=|z|\ge d_0=2.85\),
\[
 |f(z)|\le t+\sqrt{(t+.348)^2-2\log(.00005)}\le2t+2.70.
\]
Differentiate the Gaussian density at fixed observation to get
\[
 e''(s)=2+\mathbb E[(Z^2-1)f(Z)^2-4Z(f(Z)-f(0))].
\]
Bound \((d_0^2-1)\mathbb E f(Z)^2\) by \((d_0^2-1)E\). The remaining integrand is nonpositive up to \(d_0\). Above it, \(z(f(z)-f(0))\ge t(|f(z)|-B_0)_+\). Maximize the resulting convex quadratic on \([B_0,2t+2.70]\), with smaller values of \(|f|\) covered by the first endpoint. For \(d_1=3.05\) we have
\((d_1^2-d_0^2)(2t+2.70+B_0)\le4t\) for \(t\ge d_1\), while \((t^2-d_0^2)(2t+2.70+B_0)\le4t\) on \([d_0,d_1]\), by dividing by \(t\) and checking \(d_1\). Thus
\[
 e''(s)\le2+(d_0^2-1)E+
 \mathbb E\left[B_0^2(Z^2-d_0^2)_++(Z^2-d_1^2)_+(2|Z|+2.70)^2\right]
 <3.84957415.
\]
The last bound uses the recurrence for \(\int_t^\infty z^j\phi(z)\,dz\). The inverse branch is \(s+e'(s)/c\), with derivative at least \(1/L\) by the upper slope inequality. Hence the nonterminal slope exceeds .02035844. Use \([.0203,.039675]\) off the terminals and \([0,.04330]\) on them. The sharper .04240 suffices for the initial terminal moments.

## 3. Gaussian panel enclosures

For a Gaussian panel \([x,x+\lambda]\) write \(\bar x=\mathbb E_i X\), \(W=X-\bar x\), \(g=\bar x-x,\ w=\lambda-g\), \(M_j=\mathbb E_i W^j,\ V=M_2\). Let \(A,R\) be the endpoint densities divided by the mass in left-to-right order. Integration by parts gives
\[
 \bar x=25(A-R),\qquad M_{j+1}=25(jM_{j-1}+A(-g)^j-Rw^j)-\bar xM_j,\qquad M_0=1,\ M_1=0.
\]
Translation tilts by \(e^{-\Delta x\,(X-x)/25}\) up to a constant. Changing the right end adds mass there. After recentering this gives
\[
 dg=-V\,dx/25+wR\,d\lambda,\qquad
 25\partial_xM_j=jVM_{j-1}-M_{j+1},\qquad
 \partial_\lambda M_j=R(w^j-M_j-jwM_{j-1}).
\]
Also \(gA+wR+V/25=1\) by simultaneous translation. Hence both distances increase with length, while \(g\) decreases and \(w\) increases with start. The reciprocal endpoint density ratios are integrals of translated density ratios, so \(A,R\) both decrease with length and respectively increase and decrease with start. These are exactly the corners of `source.source`.

Even centered moments increase under interval inclusion. In rank coordinates \(I(p)=\gamma(\Gamma^{-1}(p))\) is concave, with \(I''=-1/(25I)\). The conditional quantile derivative for a rank interval \([a,a+m]\) is \(m/I(a+pm)\). It increases under inclusion, since the enlarged rank point is a convex combination of the old point, of weight old mass over new mass, and a point of \([0,1]\). After centering, the quantile difference is increasing with mean zero. Subtract a supporting affine function of the convex test function at the common crossing to compare its expectations.

For fixed length the variance decreases with the absolute midpoint. By reflection take the midpoint nonnegative. The two reflections about zero and about the midpoint place the mean between them. For \(y>0\) the centered density difference at \(y,-y\) is nonpositive until the shorter left half ends and nonnegative afterwards. Its first moment is zero, hence its third moment is nonnegative. Apply \(25\partial_x V=-M_3\). Thus for \(x\in[A_0,B_0]\), \(\lambda\in[C,D]\), use the start nearest \(-D/2\) at length \(D\) for the variance upper \(V_*\), and the more distant endpoint from \(-C/2\) at length \(C\) for the lower.

Differentiating twice gives
\[
 625\partial_x^2 M_j=M_{j+2}-(2j+1)VM_j-jM_3M_{j-1}+j(j-1)V^2M_{j-2}.
\]
For \(j=4\) the lower is \(-5VM_4\), by \(M_3^2\le V(M_4-V^2)\), \(M_6V\ge M_4^2\) and \(z+16/z\ge8\) with \(z=M_4/V^2\). The upper is \(D^2 M_4+12V^3\). For \(j=6\) use \(|M_3 M_5|\le M_4\sqrt{V M_6}\le VM_6\) for the lower \(-19VM_6\). Put \(\epsilon=(B_0-A_0)^2/5000\). Comparing with a chord, the maximum of \(M_j\) at length \(D\) is at most the maximum endpoint value plus \(k_j\epsilon V_*\) times the maximum itself. Consequently
\[
 U_j=\frac{\max_{x=A_0,B_0}M_j(x,D)}{1-k_j\epsilon V_*},\quad (k_4,k_6)=(5,19),\qquad
 M_4\ge \min_{x=A_0,B_0}M_4(x,C)-\epsilon(D^2 U_4+12V_*^3).
\]
The code checks positive denominators. For \(M_3\) start with \(\pm\sqrt{V_*U_4}\), then intersect three times with its value at the rectangle center plus the two partial derivative intervals times the corresponding centered coordinate intervals. Each derivative bound holds over the entire rectangle, including after each intersection. This verifies `source.variance` and `source.xdata`.

For \(W_*=\chi(X)-\mathbb E_i\chi(X)\), \(|W_*-W|\le2\delta\). Both variables are bounded by ten. The endpoint distances change by at most \(2\delta\), while the \(j\)th moments change by at most \(2\delta j10^{j-1}\). Thus `xdata` may add the symmetric radii \(3\cdot10^{-11}\) for distances and \(5\cdot10^{-10},7\cdot10^{-9},9\cdot10^{-8}\) for orders \(2,3,4\). Only add \(1.3\cdot10^{-5}\) to the sixth upper. The secant calculation uses the Gaussian quantities without these enlargements.

## 4. Action moments and the two endpoint gains

Write \(Y=S-u\), \(m_j=\mathbb E_i Y^j\) and \(M_j^*=\mathbb E_i W_*^j\). Write \(g_*,w_*\) for distances from the contact-state mean to its left and right endpoints. For slope bounds \(l,L\), the centered quantile of \(LW_*\) minus that of \(Y\) increases with zero mean. The same crossing argument gives
\[
 l^2M_2^*\le m_2\le L^2M_2^*,\qquad
 m_4\le L^4M_4^*,\qquad m_6\le L^6M_6^*.
\]
The first inequality also follows by squaring the lower difference bound on two independent copies and dividing by two. The support of \(Y\) lies in \([-Lg_*,Lw_*]\cap[-.364,.364]\), by averaging differences from each endpoint and using the width. Cauchy–Schwarz bounds \(|m_3|\le\sqrt{m_2m_4}\), \(|m_5|\le\sqrt{m_4m_6}\). These are the radii in `source.rough`. Its additional variance ceiling .00942 follows from the initial .00910 below. `store_traces` uses the lower variance on the first three-spacing profile and on every measured update. Omitting it at the initial four-spacing profile preserves inclusion.

The following rows bound \(m_2,|m_3|,m_4\). Extend the panel to length 8.77 and use \(L=.039675\), except in row 4 where the length and slope are 9.02 and .04240. Add \(10^{-9}\) to both ends outward except at the lower end of row 0. Orient the middle group to have start \(-\min(t_0^+,t_0^-)\ge-4.385\), since its Gaussian length is at most 8.77. All extended midpoints are nonnegative. In each row use the leftmost start for the variance upper, divide the full range into three equal parts for the chord bound on \(M_4\), then add the stated allowances to the source moments. For action variance \(v\le v_*\) and fourth upper \(f_*\),
\[
 m_3^2=\operatorname{Cov}(Y,Y^2)^2\le v(f_*-v^2)
 \le z(f_*-z^2),\qquad z=\min(v_*,\sqrt{f_*/3}).
\]

| Row | Nominal start range | \(m_2\) | \(\lvert m_3\rvert\) | \(m_4\) |
|---|---|---|---|---|
| 0 | [−4.385,.96] | .00910 | .000900 | .000164 |
| 1 | [−.96,7.54] | .00859 | .000887 | .000162 |
| 2 | [5.20,15] | .00606 | .000729 | .000125 |
| 3 | [10.25,19.35] | .004024 | .000496 | .0000772 |
| 4 | [15.35,27.66] | .003008 | .000380 | .000057 |
| 5 | [9.53,19.35] | .00428 | .000530 | .000084 |

The compact pairs use rows \((0,1),(1,2),(2,5),(5,4)\). On a short wing \(t_1\ge7.32+2.21\) before conversion of cuts, so row 5 covers the penultimate group, and row 5 implies row 2. Row 3 implies row 5. For the conditional norm below, even replacing .04240 by .04330 in the terminal variance test gives \(L^2 M_2^*<.01\).

For the endpoint gain, orient the endpoint \(x\) to the right. Write \(Z_0=x-X\), \(Z_*=\chi(x)-\chi(X)\) and
\(D_0(v)=S_*(\chi(x))-S_*(\chi(x)-v)\) along the branch. Extend linearly to distance 10 with slope in \([l,L]\). Let \(D_*\) be the saving in frozen contact cost from using the trace instead of \(u\). Integrating stationarity yields
\[
 D_*/c=\max_{0\le w\le10}\left(w\,\mathbb E_iD_0(Z_*)-\int_0^wD_0(v)\,dv\right).
\]
Indeed at a maximizer \(D_0(w)=\mathbb E_iD_0(Z_*)\) the right side is \(\int_0^w v D_0'(v)\,dv\), precisely the integral of the price derivative from the mean action to the trace. Replacing \(Z_*\) by \(Z_0\) changes the saving by at most \(\kappa=20cL\delta<7\cdot10^{-13}\).

Here is the Gaussian bound for the replacement. Write \(F,Q\) for the distribution and survival of \(Z_0\), and \(h=\mathbb E_i Z_0\). The truncated Gaussian has increasing hazard, since log concavity makes \(Q/\text{density}\) decreasing by integrating translated density ratios. Thus \(Q(t+v)\le Q(t)Q(v)\) and \(hF(b)\le\int_0^bQ\). By integration the expression being maximized equals
\(\int_0^{10}D_0'(v)[wQ(v)-(w-v)_+]\,dv\).
At \(w=h\) the kernel is nonnegative, since \(hF(v)\le v\), with integral \(h^2/2\). For general \(w\) the negative part integrates to \(N(w)=\int_0^w (wF(v)-v)_+\,dv\), zero for \(w\le h\). For \(w>h\) differentiate almost everywhere. With \(b\) the largest root in \([0,w]\) of \(wF(b)=b\),
\[
 N'(w)\le\int_0^b F(v)\,dv\le b-hF(b)=b(1-h/w)\le w-h.
\]
Consequently the positive part integrates to at most \(wh-w^2/2+(w-h)^2/2=h^2/2\) for \(w>h\), and to at most \(h^2/2\) for \(w\le h\). The replacement gain is \(a\sigma h^2\) with \(l\le\sigma\le L\).

Both \(h\) and \(h_*=\mathbb E_iZ_*\) exceed .5. Indeed the absolute log density derivative on these panels is below \(36.3/25<1.5\), so the endpoint distance dominates an exponential of rate 1.5 truncated at 4.75, of mean \(1/1.5-4.75/(e^{7.125}-1)>.66\). Thus
\[
 |D_* /(a h_*^2)-\sigma|\le
 \kappa/(a h_*^2)+L(2\delta/h_*)(2+2\delta/h_*)<10^{-10}.
\]
For terminal groups the exact ratio \(D_* /(a h^2)\) is admissible too, using .04240 in this argument and the .04330 cap in the solver. This explains the enlargement before the slope intersection in `balance.trace`.

## 5. Scalar enclosures before the first measured update

Let \(p_i\) denote compact mass, \(\ell_i=\log(p_i/p_{i+1})\), \(P_i=e(u_i)\). Let \(H_i\) be the integral of the adjacent pair error derivative over the inner label, divided by the outer compact mass. Let \(L_i,R_i\) be the pair increments at the inner and outer means, \(v_i\) the separate error of label \(i\) including its ray if present. Write \(L_n=0,\ R_{-1}=L_0^{\rm opp}\). These \(v_i\) are costs, distinct from action variances. The compact pressure, increment and derivative estimates below use the posterior of the indicated populations. The stationarity equations use the full posterior.

For two points of masses \(e^\ell,1\) let \(f\) be their binary error and \(F=-f_d\). Use
\[
 H_i=\tau_i F_i,\qquad L_i=\lambda_i e^{-\ell_i}f_{\ell,i},\qquad
 R_i=\eta_i(f_i-f_{\ell,i}),\qquad
 P_i=v_i+R_{i-1}+L_i+\epsilon_i .
\]
The initial compact bounds in `entry.verify` use the preceding moment rows, L's compact kernel and C's degree-seven angular remainder, on \(6\times2,9\times3,9\times3,12\times4\) equal rectangles. After including the last ray, the columns in `spacing26.COEF` are

| Edge | \(\tau\) | \(\lambda\) | \(\eta\) |
|---|---|---|---|
| 0 | [.984,1.057] | [.942,1.051] | [.949,1.054] |
| 1 | [.980,1.065] | [.923,1.053] | [.953,1.066] |
| 2 | [.980,1.046] | [.942,1.037] | [.969,1.047] |
| 3 | [.87,1.16] | [.87,1.11] | [.94,1.08] |

For clarity, the active half integrals use `integral.use_power_bounds` and `verification/methods/Binary.py`. For \(0\le v\le1\), the polynomial \((T_8(3)-T_8(1-2v))/(1+v)\) divided by \(665857\pm1\) bounds the reciprocal. Integrate it against the nonnegative half integrands for orders 0,1,2. To verify the extension, let \(M_j\) be the moments on \(t\ge0\) of \(e^{-zt-t^2/2}/(1+e^{-dt})\), \(z>0\), and \(r_j=M_j/M_{j-1}\). With \(\mathbb E_j\) normalized after multiplication by \(t^j\), integration by parts gives
\[
 j/r_j=r_{j+1}+z-\mathbb E_j[d/(1+e^{dt})].
\]
Ratios increase by Cauchy–Schwarz and the last expectation decreases in \(j\), since increasing the power tilts toward larger \(t\). At \(j=1\) this gives \(z-\mathbb E_1[d/(1+e^{dt})]=(M_0-M_2)/M_1\). Thus for \(j\ge1\), \(q_0=(M_0-M_2)/M_1\),
\[
 \frac{j}{z+U(j+1)}\le r_j\le U(j)=\frac{\sqrt{q_0^2+4j}-q_0}{2}.
\]
The smaller complement has rate \(z+d\), so it obeys the same rule. Subtract its enclosed moments from the raw half-Gaussian moments obtained by parts. This is `Binary.power_half` through order six. The monotone corner test is L's ordered integral lemma on the *unnormalized coordinate* \(s+\ell\) before division by the appropriate powers of \(d\).

The outgoing ray remains attached to its terminal label. Its mass ratio \(r_{\rm tail}=q(T)/(q(t_{n-1})-q(T))\) is below .020 by the end and length minima \(20.90,5.12\), or .00117 at a censored end by \(27.66,6.68\), allowing the indicated shifts. Increasing Gaussian hazard makes the quotient decrease with end at fixed length, or with length at fixed end. For refinements substitute the current lower bounds for \(t_{n-1},b_{n-1},\alpha\) into \(q(t+b+\alpha)/(q(t)-q(t+b+\alpha))\), using 4.209 for \(\alpha\) in the censored case. Using the respective caps .00667 and .028, or .00445 and .028 in `measurements.adapt`, is conservative.

L's `Continuation.tex` gives the initial multiplier errors as the larger of the two products of the respective ratio bounds with \((11.88,5.01,1.89)\) and \(10^{-6}(47,24,6.9)\). Only after checking \(6.6<d<8.2,\ 0<\ell<8\) on each terminal pair use \((5.315,3.335,1.673)\) and \(10^{-8}(12.6,8.69,3.76)\). For separate compact cost use \(v_i\le m_2^2\exp(m_2+.364^2)<.000122\) without a ray. Indeed the centered report has denominator at least \(e^{-m_2/2}\) and the squared numerator norm is \(\mathbb E UU'e^{UU'}\le m_2^2e^{.364^2}\) for independent centered draws. With a ray use the separate terminal bound in L's `Continuation.tex`, \(v_n<.02460\) initially. `verification/entry/L63/ray_rational.py` checks both tables of smaller upper bounds for `spacing26.population`. The supremum in `measurements.tail_rate` occurs at the greater of the ray lower offset and \((\sqrt{.364^2+4/(\theta(1-\theta))}-.364)/2\). Taking the minimum of valid upper bounds separately for each case, then the maximum over the two cases, gives `adapt`.

For the sender term
\[
 T_{\rm ray}=c\,r_{\rm tail}\mathbb E[S-\chi(X)\mid X>T],
\]
the mean of \(\chi(X)-P_*\) on the ray is below \(4.40+25/(20.90-\delta)+2\delta<5.60\). The lower bound for \(S\) is \(P_*\) or \(P_*+4.96\) by order. Comparing a contact to \(P_*\) gives \(S-\chi(X)\le\chi(X)-P_*+.75\), since \(\chi(X)-P_*\ge2.85\) and \(\sqrt{2.85^2+.17/a}-2.85<.75\). Hence the conditional displacement belongs to \([-5.60,6.35]\) or \([-.80,6.35]\) and \(T_{\rm ray}\in[-.0031,.0144]\).

The whole derivative integral vanishes by conditioning \(2(S-G)(1-G')\) on observation. This product is integrable by Cauchy–Schwarz and \(\mathbb E[G'(S+Z)^2]\le\mathbb E Z^4\), since \(G'\) is also the posterior variance of \(Z\). Taking successive differences of cumulative pressures and using stationarity gives
\[
 H_i=c(b_i-g_{i+1})+N_i,\qquad
 N_i=\delta_i+
 \begin{cases}e^{-\ell_{i+1}}H_{i+1},&i+1<n,\\T_{\rm ray},&i+1=n.\end{cases}
\]
L's `Remote.tex` bounds either the site error or the cumulative pressure error by \(4B_2+26B_3\), with \(B_j=1.08(jh+1)^3e^{L_j-(j-1)h^2}\), \(L_2=5.765,\ L_3=25.554\). Use \(h=4.92\) initially, \(h=6.07-.364=5.706\) only after proving \(d>6.07\). The cumulative errors are differenced with coefficient \(e^{-\ell_{i+1}}\le1\). The contact shift costs \(c\delta\) in the pressure. The resulting site and pressure allowances are respectively \((.00008,.00018)\) and \((10^{-7},2\cdot10^{-7})\), including the following adjustment.

Equality of trace prices at a cut gives
\[
 cd_i k_i=P_{i+1}-P_i+a(\sigma_i^+w_i^2-\sigma_{i+1}^-g_{i+1}^2)+\rho_i,\qquad |\rho_i|\le c(8.98)\delta+2\kappa<9\cdot10^{-12}.
\]
For the shifted computation take \(\widetilde P_i=P_i+10^{-10}+\sum_{j<i}\rho_j\) on each wing. The shared middle price has the same adjustment, and the sum has at most four terms. The adjusted prices remain in \((0,.21)\) and the extra site error is below \(2\cdot10^{-10}\), covered by the displayed allowances. Thus the solver can use the tie formula without \(\rho_i\). Positivity of the three multipliers gives \(0<L_i,R_i<.211\) at existing edges. Backwards from the ray, \(H_i<5\) follows from \(c(4.81+10^{-9})+.0144+.00018+5e^{-.765}<5\). Finally
\[
 .21+a(.04330)(9.02)^2<c(.92)(4.92)
\]
gives \(|k_i|<.92\). This verifies all initial price and spacing boxes.

## 6. The scalar passes and change of chain length

In `spacing26.geom` intersect in both directions using \(v=u+d,\ r=d/2+k,\ b=d/2-k,\ t=u+r=v-b,\ k=(r-b)/2\). For `population` use lengths \(r_0+r_0^{\rm opp}\), then \(b_{i-1}+r_i\) and finally \(b_{n-1}+\alpha\). Thus the central group is always the entire interval \([-t_0^{\rm opp},t_0]\) in these coordinates. Its mean distances come from §3 and reflection.

For `corr` and `squeeze` use L's `Pressure.tex`, “Separated Gaussian pairs.” The outer increment is at least \(.91(f-f_\ell)\) and at most .211, so \(|\ell|<.175d^2\) by the entry argument there. On \(d\ge4.91,\ |\ell|\le.176d^2\) the response \(F\) decreases in \(d\) and increases in \(\ell\). For the normalized point moments \(\mathcal R_j=I_j/I_0\) of L set \(\theta=\ell/d^2,\ z=\mathcal R_1/d,\ p=1/4-d^{-2}-\mathcal R_2/d^2\). Then \(z\) lies between \(0,\theta\) and within \(\pi|\tan(\pi\theta)|/d^2\) of \(\theta\). Also \(z^2\le \mathcal R_2/d^2\le \theta^2+\pi^2/d^4\). Hence \(L_i/H_i\) and \(R_i/H_i\) are obtained from \((1/2\mp z)/(dp)\) by multiplying by \(e^{-\ell_i}\lambda_i/\tau_i\) and \(\eta_i/\tau_i\), respectively.

In a backward step put \(Y_0=N_i+c(d/2-g_{i+1})\), \(B_1=(R_i-L_i)/H_i\). Let \(D_1\) be the tie numerator less \(R_i-L_i\), using the two separate costs, the difference of site errors, slope gains, \(L_{i+1}\) and the negative predecessor increment (the opposite \(L_0\) at \(i=0\)). Then
\[
 H_i=Y_0-ck,\quad cdk=D_1+B_1H_i,\quad
 H_i=\frac{dY_0-D_1}{d+B_1},\qquad ck=\frac{D_1+B_1Y_0}{d+B_1}.
\]
`iterate` checks the denominator, intersects these identities in both factored and unfactored forms and passes \(e^{-\ell_i}H_i\) inward. For the direct tie intersection using the two total prices, retaining an additional interval of radius .00016 is harmless.

At a test spacing \(x\), put \(b'=r_{i+1}\) or the terminal \(\alpha\). The quantity \(u+x-\mathbb E[X\mid u+x/2+k<X<u+x+b']\) is increasing in \(u,x\) and decreasing in \(k,b'\), since the conditional mean increases with each endpoint and their derivatives sum to at most one. Therefore a positive lower for the pressure residual at \(x\) excludes \(d\le x\), a negative upper excludes \(d\ge x\). Move \(\ell\) first, then \(d\), in the permitted strip. If the lower \(\ell\) already exceeds \(.175x^2\) then \(d\le x\) is impossible. Omit the upper exclusion when its corner is outside the strip. This proves the five bisections per side.

**Short extension.** `joincheck.extension` first applies 22 such passes on the closed short range \([-.012,1.65]\). Its supplementary `center` bound follows from
\[
 u_1\ge7.50-.039675\,\mathbb E_1(7.50-X)_+-.039675\delta
\]
on a short wing, by comparing to the fixed point above 7.50. Use the two lower conditioning endpoints by stochastic order. The upper analogue on an original long wing uses the two upper endpoints and the positive part of \(X-7.50\). A \(10^{-10}\) enlargement covers either case. Enlarging each of the seven computed quantities by another \(10^{-10}\) also covers the contact cut, giving
\[
 \beta>.68,\quad 21<u_3<22.68,\quad 17.55<t_2<19.24,\quad
 6.96<d_2<7.34,\quad3.47<r_2<3.90,\quad3.25<b_2<3.68,\quad4.16<\ell_2<5.
\]
These bounds give \(20.804<y<22.876,\ 3.054<y-t_2<3.876\) for the old terminal center in contact coordinates. Use H63's short extension at this point, with its true cut \(23.654<T_*<27.276\), its improved slope .039609 and the next center \(26.254<y'<31.476\). The old terminal becomes nonterminal with radius below .175. Its incoming edge fits row 2 by the seven inequalities. At the new edge use the gap 5.27 and \(8.60+.175+.196<8.98\) for the spacing, \([2.85,4.40]\pm.175\) for \(r_3\), \([2.28,4.61]\pm.196\) for \(b_3\), so row 3 holds after conversion. The first two edges persist. **The positive first neighbor may still be above 7.50.** Accordingly `B.coarse` resets its \(u_1\) interval to \([2.68,11.02]\) when \(n=4\) and does not reapply the inside-window test. The negative wing remains an original long wing. A negative \(\beta\) can now arise only on two original long wings, so reflect the entire law in that case.

**Remaining short case.** For \(n=3\), the two fixed points adjoining the signed left cut sum to at most zero. The departure from slope .03 along each branch is at most .009701. Averaging the corresponding upper lines and using \(2(.009701)4.40+.06\delta<.088\) gives
\[
 2\beta-d=2(k-t_0^-)\le
 U=\frac{.03(g_+-g_- -2k)+.088}{.97},
\]
where \(g_+\) is the middle rightward distance to the signed left cut, \(g_-\) is its neighbor's leftward distance, and \(d,k\) belong to that edge. Thus \(t_0^-\ge k-U/2,\ \beta\le(d+U)/2,\ u_1^-\ge(d-U)/2,\ d\ge2\beta-U\). These are the four intersections of `B.closer` after each scalar pass and each joint stage.

Use 26 scalar passes for each of \((n,\beta)=(4,[0,.057]),(4,[.057,1.65]),(3,[1.65,3.67])\). The last case uses six extra passes with the first left edge test of C, `B.translate`. To see the signs, hold the successor pressure plus error \(V_0\) fixed and put
\[
 \Psi=\tau F-c(b-g_{\rm out})-V_0,\quad
 z_0=(w_{\rm in}+g_{\rm out})/25,\quad
 (-\kappa,p)=\nabla\log F,\quad \nu=V_{\rm out}/25.
\]
Here \(V_{\rm out}\) is the source variance. With endpoint ratios \(A=A_{\rm in},R=R_{\rm out}\), §3 gives
\[
 \partial_d\Psi=\tau F[-\kappa+p(z_0+A-R)/2]-c(1+\nu-w_{\rm out}R)/2<0,
\]
\[
 \partial_k\Psi=\tau Fp(z_0+A+R)+c(1-\nu-w_{\rm out}R)>0 .
\]
The other derivatives in \(b_{\rm prev},r_{\rm next},\tau,u_i\) are \(\tau Fp A,\ R(c w_{\rm out}-\tau Fp), F,\ \tau Fp z_0-c\nu\). The program checks the first three signs and uses the last derivative over the interval about its midpoint. The successor term includes the .00018 allowance. The conclusions \(6.07<d<8.2,\ -.555<\ell<8\) and \(6.6<d,\ 0<\ell\) on the last edges are tested by `source.initial` before any tighter estimates are used.

**Last endpoint.** In `source.force`, now use the tighter remote allowance in the same backward relation. The last outer increment equals \(H_{n-1}(\eta/\tau)(1/2+z)/(dp)\). Add the separate cost and \(10^{-7}\), capped at .21, for the price upper. The formula has at least \(10^{-10}\) slack over the true price by the remote bound and the initial .21 slack. `crossing26.bound` applies the harmonic estimate in L's `Pressure.tex`, “Error before a switch,” with \(h=.135,\ V=.005,\ A=6.5\). With lower bounds \(t,b,\alpha_0\) it uses \(L_0=\min(10.2,\log(q(t)/q(t+b+\alpha_0)-1)-.003)\) by increasing hazard. For a real departure with offset \(z>4.60\) use
\(\alpha\ge z/2+(e(\mu+z)-P_{\rm upper})/(cz)\) through \(z=9.30\), since \(c(9.30)\delta<10^{-10}\). Larger offsets give \(9.30/2-.27/(c\,9.30)-\delta>4.19\). The cap 4.19 admits an artificial endpoint. Starting from 2.65, each of the five iterations therefore preserves the true lower bound.

## 7. The local branch update in the active script

Take one group and use the centered variables of §4. Put
\[
 D(y)=cy+e'(u+y)-e'(u),\quad K=D'(0),\quad H=D/K,\quad s=c/K.
\]
Then \(K\ge c/L>0,\ s\le L\) and
\[
 H(Y)=B+sW_*,\qquad
 KB=c(\mathbb E_i\chi(X)-u)-e'(u),\qquad B=\mathbb E_i H(Y).
\]

**Taylor remainder.** For compact mass \(p_*\) put \(K_0=m_2-2\log p_*<38\) and \(k(v)=(G(v)-v)^2+2G'(v)\). Jensen on the compact mass and the entropy bound give \(k(u+x)\le2(x^2+K_0)\), since \(G'\) is the posterior variance. Integration by parts gives \(1+e(u)=\mathbb E k(u+Z)\). Thus
\[
 \mathbb E(k(u+Z)-Z^2)^2\le2K_0(1+e(u))+3<100.
\]
The Gaussian convolution may be differentiated or expanded in Hermite polynomials by this bound, or directly by quadratic domination. Pairing with \(\operatorname{He}_2\) gives \(|e''(u)-2|\le\sqrt{200}\), justifying \(K<100\). Bessel's inequality gives \(\sum_{j\ge3}e^{(j)}(u)^2/j!<100\). The omitted terms in \(e'(u+y)\) starting with \(j=7\) have modulus at most
\[
 10|y|^6\sqrt{\frac7{720}\left(1-\frac{8(.364)^2}{49}\right)^{-1}}
 <.998 |y|^6\quad(0<|y|\le .364).
\]
Indeed the series of squared Cauchy–Schwarz weights has consecutive ratio \((j+1)y^2/j^2\). Therefore
\[
 D(y)=K y+\sum_{j=2}^5 D_j y^j + D_6(y)y^6,\qquad
 D_j=e^{(j+1)}(u)/j!,\qquad |D_6(y)|\le.998.
\]

**Input from the derivative calculations.** `P/derivatives.py`, function `deriv`, adds the compact separate derivative, L's remote derivative error, both adjacent increments where present and the ordered-ray changes of the pair and separate report. For derivative order \(j=2,\ldots,6\) these inputs are divided by \((j-1)!\). The increment in the negative direction takes sign \((-1)^j\). The separate compact main term before division is \(2\mathbf1_{j=2}-2jm_j\) with the error in L's `Derivatives.tex`. For the sixth moment even a symmetric enclosure about zero is valid. The remote term is L's “Local measurements with ordered tails” at \(h=5.706\). For the signed compact increment the active routine is `LowDegree.compact(...,scaled=True)`. It moves \(d^j/(j-1)!\) from the Hermite pair to the point mass factor as in C. Use the pressure divided by its full multiplier for the point normalization, and multiply by the outer/inner mass ratio only when the tested site is inner. The ray derivative requires the original unscaled mass factor. Finally add \(c\) to the first entry and intersect with \([c/L,100]\). This gives `D[1:6]`. `D[6]` is the independent remainder interval above.

**Powers.** Write \(p_j=D_j/K\). The active computation tests \(|p_j|<1/2\) and \(m_2<.01\). Then
\[
 |B|\le\tfrac12 m_2\sum_{i=0}^4(.364)^i<.007812<.01,
\]
which justifies the explicit clip. For \(1\le j\le4\) write
\[
 H(y)^j=y^j+\sum_{i=j+1}^5 h_{ji}y^i+y^6 R_j(y),\qquad
 C_j=\sum_{i=j+1}^5 h_{ji}m_i+\mathbb E_i[Y^6R_j(Y)].
\]
All coefficients below degree six are fixed. For each \(y\) the remaining quotient is enclosed by the interval polynomial formed from the degree-six-and-higher coefficients of the same power with \(p_6\) allowed anywhere in its interval. Multiplying its range on the current support by \([0,m_6^{\rm upper}]\) is valid since \(Y^6\ge0\). Thus `balance` does not freeze the Taylor remainder across the population. For \(M_0^*=1,M_1^*=0\) set
\[
 T_j(B)=\sum_{i=0}^j\binom ji B^{j-i}s^i M_i^*.
\]
The exact identities are \(B=C_1,\ m_j=T_j(B)-C_j\) for \(j=4,3,2\). Start with \(B\), perform three rounds in this descending order and refresh \(B\) after each round. Also intersect with \(m_4\ge m_2^2\), \(m_5\in m_4[\inf Y,\sup Y]\) and \(m_5^2\le m_4m_6\). Each intersection retains the same unknowns. The fifth-order inclusion follows from \(Y^4\ge0\).

**Traces.** For sign \(o=\pm1\) write \(h=g_*\) or \(w_*\) for the positive distance of that endpoint from the contact-state mean and \(x=ohz\) for the action displacement at that endpoint. By averaging the upper slope, \(0\le z\le\min(L,.364/h)\). Put \(A=c+oKB/h\). For each admissible endpoint value of the remainder coefficient, \(D(x)/x\) is evaluated as a polynomial extended by \(K\) at zero. At the true trace we have
\[
 z=A/(D(x)/x).
\]
Intersect three times, checking positivity and restricting \(x\) to the current support each time. At the endpoint the cost saving is \(oh A x-\int_0^x D(y)\,dy\). Consequently
\[
 \frac{D_*}{h^2}=\frac{A^2}{2K}-\frac K2(z-A/K)^2
       -z^2 x\sum_{j=2}^6\frac{D_j x^{j-2}}{j+1}.
\]
In this integral the last coefficient means \(7\int_0^1 t^6D_6(tx)\,dt\), still in \([-.998,.998]\), independently of the endpoint value. Multiplying by \(25=1/a\), adding radius \(10^{-10}\) and intersecting with the slope range therefore encloses the Gaussian gain coefficient of §4. Monotonicity restricts the support to the interval between the two traces. Finally, the positive polynomial lower \(P_0=\inf(H(y)/y)\) on this support gives
\[
 m_6^{1/6}\le (|B|+s(M_6^*)^{1/6})/P_0
\]
by the triangle inequality in \(L^6\). Intersect the sixth upper and refresh the two fifth-order bounds.

**Optional conditional estimate.** The \(2/3\) statement in `verification/Guide.md` can be read as follows. Freeze \(s,M_j^*,p_2,\ldots,p_5,m_5\) and the four sixth-order remainder expectations. For \(|B|\le.01\), the map
\[
 (B,m_2,m_3,m_4)\longmapsto(C_1,T_2-C_2,T_3-C_3,T_4-C_4)
\]
has absolute Jacobian bounded entrywise by
\[
 \begin{pmatrix}
 0&.5&.5&.5\\
 .02&0&1&1.25\\
 .0303&0&0&1.5\\
 .017&0&0&0
 \end{pmatrix}.
\]
Indeed \(h_{23}=2p_2,\ h_{24}=2p_3+p_2^2,\ h_{34}=3p_2\), and \(T'_j=jT_{j-1}\). Use \(s^2 M_2^*<.01,\ s|W_*|\le.04330(9.02)<.391\) for the last two rows. In the norm \(\max_j |x_j|/w_j\), \(w=(1,.4,.17,.05)\), the induced bound is \(101/160<2/3\). The Lipschitz estimate does not require a self-map. It applies only to the four equations with the listed inputs held fixed.

## 8. Signed indices, active changes and numerical checks

In `source.profile` the left wing \(B_-\) is reversed and its means and cuts are negated, so the ordered spacings and log ratios are
\[
 (d^-_{\rm rev},d^+),\qquad(-\ell^-_{\rm rev},\ell^+).
\]
The unique middle is index 4. Reversing the left terminal swaps its two distances and negates the third source moment. All other panels are evaluated in the signed left-to-right coordinates with the appropriate lengths. In the action list each group is stored as
\[
 (\operatorname{range}Y,\ m_2,\ m_3,\ m_4,\ m_5,\ m_6^{\rm upper}).
\]
Intersections with old records use the smaller of the two *upper* sixth bounds. Reflection negates the support and odd moments only. For outward sign \(o\) the \(i\)th group has signed index \(4+oi\), and its gain pair is reversed if \(o=-1\). Thus both views of index 4 use the same central action law. Each wing retains its actual opposite endpoint. For the derivative calculation let \(\ell_b\) now denote a log ratio in the signed array. The derivative at index \(i\) toward a neighbor \(i+o\) uses edge \(b=\min(i,i+o)\), outward edge index \(3-b\) on the left or \(b-4\) on the right, log ratio \(o\ell_b\) and both populations in that same orientation. Only indices 0 and \(n+4\) carry rays.

`B.pair_update` updates the separate compact error cap for the inner label at each edge, including the same middle cost on both views, and the three signed multipliers from `LowDegree.compact`. The final pair alone gets the ray allowance `.fe` from `adapt`. The separate terminal error already includes its own ray. In `store_traces` the first profile has no incoming old record. It uses the slope and Gaussian bounds to update the pairs. Each later profile computes the derivatives at all means using the current signed records, then computes the new moments and gain bounds before the new pair update. The following is the order of the calls, with a profile just before each listed block of joint comparisons.

| Right spacings | \(\beta\) | Joint comparisons per block | Reference parts per block | Measured branches |
|---|---|---|---|---|
| 4 | [.057,1.65] | 4,2,2 | 4,8,12 | \(2\cdot9=18\) |
| 3 | [1.65,3.67] | 4,2,2 | 4,8,12 | \(2\cdot8=16\) |
| 4 | [0,.057] | 4,2,2,2 | 4,4,4,4 | \(3\cdot9=27\) |

The last additional `conditional` comparison in `B` uses estimates available only after the subsequent price argument. It neither updates moments again nor supplies any premise of these 61 calls.

**Which files run.** The G.1 reference run is `verification/Phase.py`. It authenticates the 176 files in `verification/manifest.sha256`, applies the five groups of exact substitutions from `checks/shifted.py` to a private copy, and applies `Phase.prepare` to B *after* the substitutions. The substitutions relevant to inclusion are as follows.

* `P/spacing26.py` enlarges the cut, its two mean distances, the terminal endpoint and the first-neighbor test by \(10^{-10}\). These are covered in §§1 and 6.
* `P/entry.py` enlarges the start knots and the source variance and fourth upper exactly as in §§3–4. The compact multiplier table stays valid with the original moment ceilings.
* `P/source.py` adds the five distance and moment allowances of §3, using the same distance allowance twice, and enlarges the initial endpoint. It leaves the Gaussian source functions for the Jacobian unchanged.
* `verification/methods/joincheck.py` uses \(10^{-10}\) extra on the extension results. Its separate completion test changes the cost padding from \(.16(.2)(1.8)\) to \(.16(.2+1.8\delta)(1.8)(1+\delta)<.05761\), retaining the check that the padded total is below 1.05 per unit added tail mass. That comparison is subsequent to the physical measurements.
* B adds \(10^{-10}\) before the gain intersection (§4), runs the enlarged `entry.source` test at 192 bits, strengthens the action radius and coverage tests to .208 and .2503 and the two later price residual limits to .001696 and .001292. The shifted driver's older weighted margin checks are removed by `Phase.prepare` along with the old phase tests. Its current extraction checks the two errors below .00421 and .00855 on each off-center wing and keeps the eight central cut inequalities \(e_i<(200,400,600,2300)_i10^{-6}\). The four-rank sign argument is separate. The last printed string of B still mentions the old weighted check, so the operative assertions are those in the prepared source.

In particular the 56-cell historical export, old power-series reversion in `source.lift`, old `measurements.pair` and default `derivatives.arithmetic` do not enter these local moments. The current signed moment routine is degree five in the displacement and uses overlap moments through six. The high-order polynomial in the local branch equation is instead the Taylor bound on \(e'\) in §7.

**Replay and limitations.** `Proof.py` accepts the manuscript root as an argument. Use Python with assertions, `-B` and python-flint 0.9.0. It independently calculates the curvature, slope, Taylor remainder, clipping, conditional norm and all six initial moment ceilings by centered integration by parts. It checks 783 panel inputs (three starts by three lengths at each of 87 panels) with a separate raw-moment recursion. At all 61 measured updates it also recomputes the support, moments two through five and both gains by coefficient convolution, direct powers and the uncompleted gain formula. These interval overlap and point checks are diagnostics. The uniform justifications are in §§3–7. It runs the authenticated geometry, entrance and rational ray checks and the updated `entry.verify`. On a private copy it repeats the actual shifted and prepared reconstruction with run-time monitors on `balance` and `store_traces`, without changing any source file. In particular, for the *input* support radius \(h\) it separately tests \(H(y)/y\ge 1-\sum_{j=2}^6 |p_j|h^{j-1}\). The 61 calls over 10 profiles give the following strict bounds, asserted in addition to the original program's tests.

| Quantity | Bound |
|---|---|
| \(K\) | \(2.19386<K<2.75118\) |
| Largest normalized Taylor coefficient of orders 2 through 6 | \(<.45491\) |
| \(H(y)/y\) on input support | \(>.84695\) |
| Input support radius | \(<.32508\) |
| \(s^2M_2^*\) | \(<.004707\) |
| Both input source distances | \(>.89249\) |
| Updated second moment | \(.0005988<m_2<.004724\) |
| Updated sixth upper | \(<8.544\cdot10^{-7}\) |

These numerical bounds refer to the measured calls, after the initial comparison blocks. They are not assumed at startup. `Proof.log` records the replay. Its extra numerical tests do not establish the H63 occupation or attachment arguments, the separate analytic estimates of C and L for kernels and tails, or the joint secant step. The inclusion result above specifies how those inputs are used.
