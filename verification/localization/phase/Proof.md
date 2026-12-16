# Unrestricted minimizer to the eleven-panel bracket

## G.1 value route and interface

This is an independent check of the implication used in sections/geometry-details.tex, lines 326–481, and Localization.tex §2. The source law here is exactly Gaussian. All numerical intervals below are outward bounds. Files and replay instructions are in README.md.

Let \(X\sim N(0,25)\) have density \(\gamma\), distribution function \(G\) and survival \(q\). Write \(a=.04,\ V=S(X),\ Y=V+Z,\ g=g_V\) for an unrestricted minimizer with the fitted MMSE estimator. Its cost is \(J_*\). Use the independently feasible upper bound
\(U=.166922310095540647682618268095951\).
For fixed \(g\), put \(e_g(v)=\mathbb E(v-g(v+Z))^2\) and \(H(x)=\min_v\{a(v-x)^2+e_g(v)\}\). The minimizing nondecreasing sender policy and its one-sided limits attain the pointwise minimum, by continuity at limits of minimizing states. Restricted costs below always use the original source mass. Estimators are refitted only where indicated.

**Claim.** After reflection if necessary the middle group mean satisfies \(0\le\beta<.057\). There are four measured groups beyond the middle on each wing. The unique eleven-panel match satisfies
\[
 |b-1.00493\beta|<.00025,\qquad |b|<.0576.
\]
The eight inner switches differ from the matched trial by less than .0026. The actions in the nine measured groups are within .172 of their moving reference levels. Both outer ends may still be artificial. The additional physical inputs for the next step are given below.

**Upstream hypotheses.** Use optimality, the H63 measured-branch, persistence and attachment bounds, and the measured force, risk, correction and derivative inclusions of L63 and Compact comparisons. These are inputs to this argument. Likewise use the fixed-trial tangent estimate and analytic trial quadrature bounds of the manuscript. The replays here test the corresponding downstream numerical comparisons. They do not independently prove those upstream analytic bounds.

Orient each wing by \(o=\pm1\), reflecting both states and actions on the left. Let \(u_0=o\beta,\ t_i\) be the outward switch between means \(u_i,v=u_{i+1}\), \(d_i=v-u_i\), \(k_i=t_i-(u_i+v)/2\), and \(\ell_i=\log(m_i/m_{i+1})\) for original group masses. The middle group is counted once. The left wing uses rows 0,1,2,3. Initially the right either uses all four rows with \(-.162\le\beta\le1.65\) or uses 0,1,3 with \(-.012\le\beta\le3.67\) and the nearer fixed point convention.

| Row | \(t_i\) | \(d_i\) | \(t_i-u_i\) | \(v-t_i\) | \(v\) | \(\ell_i\) |
|---|---|---|---|---|---|---|
|0|[−.96,7.54]|[5.69,7.68]|[2.37,4.21]|[2.37,4.21]|[2.68,11.02]|[−.554,2.202]|
|1|[5.20,15]|[4.92,8.42]|[2.21,4.36]|[1.90,4.54]|[7.32,19.09]|[.765,4.384]|
|2|[10.25,19.35]|[4.92,8.42]|[2.58,4.32]|[1.90,4.54]|[12.42,23.44]|[1.747,5.765]|
|3|[15.35,27.66]|[5.27,8.98]|[2.57,4.58]|[2.08,4.81]|[17.85,32.06]|[2.70,8.518]|

Branches pass through fixed points of risk at most .17. Adjacent action support gaps exceed 4.92 and the last exceeds 5.27. Initially the first neighbor mean is at most 7.68 on a long wing, at least 7.32 on a short one. Nonterminal lengths lie in [4.75,8.77], distances to the fixed point are at most 4.40, slopes lie in [.0203,.039675]. Terminal lengths lie in [5.12,9.02], with inward radius in [2.28,4.61] about a fixed point \(m\in(18.05,31.86)\). Write \(T\) for the end of measurement, \(2.85\le T-m\le4.40\). The original estimator includes both full rays.

## Endpoints and the number of groups

If there is a true departure, including a switch right at the cap, the slope is at most .039609, width at most .357 and \(S(T+)>m+4.96\) in outward coordinates. Otherwise \(T=m+4.40,\ m>23.26\), slope at most .04060, width at most .363501. No gap to the unmeasured population is imposed in this case. Even using .04330, the artificial distance \(\alpha=T-u_n\) exceeds \(4.40(1-.04330)>4.209\). Real departures give \(S(T+)>u_n+4.60\), since \(|m-u_n|<.196\).

If \(l\) is the start of the last group, the ratio \(r=q(T)/(q(l)-q(T))\) decreases with both \(T\) and the width \(T-l\) in those coordinates, by increasing hazard. At \((T,T-l)=(20.90,5.12)\) it is below .020, and at (27.66,6.68) below .00117 for artificial ends. The last pressure equation keeps the signed sender term \(.08r\,\mathbb E[V-X\mid X>T]\) in outward coordinates. Its lower coefficient is −5.60 in the artificial case and −.80 in the true case, using \(V\ge m\) or \(V>m+4.96\) and \(\mathbb E[X-m\mid X>T]<4.40+25/20.90\). For the upper coefficient, comparison with \(m\) gives \(V-X\le\sqrt{(X-m)^2+.17/a}\le X-m+.17/(2a(X-m))\), hence less than 6.35 on average. The attached-ray corrections to pair force and the two risk evaluations are separate. Use L63's componentwise larger products of .00117 with (11.88,5.01,1.89) and .020 with \(10^{-6}(47,24,6.9)\), then the validated updates of the ratio and separate costs. The short and long calculations keep both possibilities wherever the endpoint distance permits an artificial end. The revised threshold 4.19 is below 4.209.

On an initially short right wing with \(\beta\le1.65\), the scalar extension comparison yields
\[
 \beta>.68,\quad 21<u_3<22.68,\quad 17.55<t_2<19.24,\quad
 6.96<d_2<7.34,\quad 3.47<t_2-u_2<3.90,\quad
 3.25<u_3-t_2<3.68,\quad 4.16<\ell_2<5 .
\]
Consequently \(20.804<m<22.876,\ 3.054<m-t_2<3.876\). By H62 row 3 and row D the departure is real, with \(23.654<T<27.276\) and old action radius below \(.039609(4.40)<.175\). The second attachment at (4.40,8.60) gives a new fixed point between 26.254 and 31.476, with \(2.28<m'-T<4.61\) and radius below .196. The former terminal incoming pair satisfies row 2 unchanged. The new spacing lies in \((5.27,8.60+.175+.196)\), with offsets in (2.57,4.58) and (2.08,4.81), giving row 3 by the H63 mass bounds. The new end may be artificial. The right first mean may now reach 11.02. No renewed first fixed point window is imposed. Equality at 1.65 goes to this long case. Negative middle means can now occur only with both wings long, so reflect the entire law there.

For a remaining short wing, the fixed points on either side of the first left switch sum to at most zero. On each of these groups \(S(x)\le .97m+.03x+.044\) by slopes in [.02,.04] and radius 4.40 in source coordinates. Let \(g_\pm\) be the mean source distances to the switch on the right and left. Adding the two expectations and using \(2\beta-d=2(k-t_0^-)\) gives
\[
 2\beta-d\le[.03(g_+-g_--2k)+.088]/.97,\qquad (d,k)=(d_0^-,k_0^-).
\]

## Enclosing the same physical solution

In coordinates \(y=(d,k)\) on the two wings, recompute the common middle mass \(G(t_0^+)-G(-t_0^-)\). Freeze the correction factors, endpoint gains, distances and ray terms at the physical solution. Use L63's backward pressure equations and equal-cost equations \(f(\beta,y)=0\). With the nine-panel boundaries \(Q_i(o\beta)\) and quartic mean references \(U_i(o\beta)\), \(U_0=o\beta\), define \(P\) by their spacings and offsets. This reference is used even in the final eleven-panel bracket. For \(v=y-P,\ r=-f(\beta,P)\), the secant system is \(Av=Tr\). On each log-force row the logarithmic mean multiplying the log difference lies between the geometric and arithmetic means of the two positive endpoint forces. This uses no logarithm of an intermediate force. The diagonal \(T\) includes the row normalizations. For every approximate inverse \(C\) the identities
\[
 v=CTr+(I-CA)v,\quad Mv=MCTr+(M-MCA)v
\]
preserve the solution under interval intersection. In particular the switch and next mean projections are \(\sum_{j<i}v_{d_j}+v_{d_i}/2+v_{k_i}\) and \(\sum_{j\le i}v_{d_j}\). The reference residual on each part is enclosed by its midpoint and the derivative of \(f(\beta,P(\beta))\) along that part. Convergence of iteration is unnecessary.

For completeness, center the state and action in a group as \(W=X-\bar x,\ p=V-u\). Write
\(D(p)=.08p+e_g'(u+p)-e_g'(u),\ K=D'(0)>0,\ B=(.08(\bar x-u)-e_g'(u))/K\).
Stationarity gives \(H_1(p)=D(p)/K=B+.08W/K\). For \(j=1,\ldots,4\) expand
\(H_1(p)^j=p^j+\sum_{k=j+1}^5 h_{jk}p^k+p^6R_j(p)\).
Use the validated derivative intervals, including a variable last remainder. For \(m_j=\mathbb E p^j\), the expectation of the correction is enclosed by
\(\sum h_{jk}m_k+[0,\overline m_6]\operatorname{range}(R_j)\).
For \(j=1\) this encloses \(B\). The coefficients of powers 2 through 6 have absolute value below \(1/2\), checked in each update, so \(|B|\le \tfrac12 m_2\sum_{j=0}^4.364^j<.01\) since \(m_2<.01,\ |p|\le.364\). For \(j=4,3,2\) subtract the correction from \(\mathbb E(B+.08W/K)^j\) to obtain \(m_j\). Use three passes with \(m_4\ge m_2^2,\ m_5^2\le m_4m_6,\ m_5\in m_4[\inf p,\sup p]\). A lower slope \(s\) gives \(m_2\ge s^2\mathbb E W^2\) by two independent copies. At a signed endpoint distance \(w\) use \(p=(B+.08w/K)/(H_1(p)/p)\), continuously extended at zero. Integrating the same Taylor bound gives the improvement from the action \(u\) to the minimizing trace \(p\) as
\[
 KBp+.08wp-\int_0^p D(t)\,dt.
\]
Dividing by \(aw^2\) and writing \(s=p/w,\ A=.08+KB/w\) gives the normalized gain used in the code. If \(D(p)=Kp+\sum_{j=2}^6 D_jp^j\), this is
\[
 a^{-1}\left(\frac{A^2}{2K}-\frac K2(s-A/K)^2-
 s^2\sum_{j=2}^6 D_j p^{j-1}/(j+1)\right).
\]
The last coefficient ranges over the full intervening segment for the integral. The two traces restrict the whole support by monotonicity, and \( \|p\|_6\le (|B|+.08\|W\|_6/K)/\inf(H_1(p)/p)\). All updates concern the same physical population.

There are 26 scalar passes, six additional short-wing passes using the nearer-center inequality, and four intersections per reference comparison. On [.057,1.65] and [1.65,3.67] the comparison counts are 4,2,2 with 4,8,12 reference parts. They leave \(\beta<3.35\) on the short wing. The central case [0,.057] uses 4,2,2,2 comparisons and four parts throughout. The two measured stages off center and three centrally give \(2(9+8)+3(9)=61\) group updates. BeforeBudget.log records the replay with the later restrictions disabled.

## A common rank statistic for the two trials

For the relevant trial use its own boundaries \(Q_i\). Put
\[
 \Pi(b)=\sum_{o=\pm1,\,i=0,1}\big[G(o t_i)-G(oQ_i(ob))\big].
\]
This is the difference in the four central cumulative ranks. In the clipped-label expression the two common constants cancel. On restricting to a common interval the common left-end mass also cancels in each term. Completing the short wing changes none of these four switches.

Suppose \(|t_i-Q_i(ob_0)|<e_i\) and \(Q_i'>1\) on the brackets. Each signed trial switch increases with \(b\). For \(\sigma=\pm1\) and \(b=b_0+\sigma h\), multiply each signed displacement by the mean density on the interval between the physical and trial switch. The **same** mean density multiplies the initial error and the boundary motion. If the sum of the inner two densities is at least \(l\) and that of the next two at most \(u\), then
\[
 \sigma\Pi(b)<-l(h-e_0)+u(e_1-h)\qquad(e_0<h<e_1).
\]
Strict monotonicity and continuity give a unique zero whenever the right side is negative.

| Trial | \(b_0\) | \(h\) | \(e_0,e_1\) | \(l,u\) | Signed margin |
|---|---|---|---|---|---|
|9|\(\beta\)|.006|.00421,.00855|.09,.051|.00003105|
|11|\(1.00493\beta\)|.00025|.0002,.0004|.126,.024|.00000270|

For nine panels the coefficients are exact integral multiples of \(10^{-14}\). For the series in \(T_j(b/3.8)\), \(3.8Q_i'\ge c_{i1}-\sum_{j\ge2}j^2|c_{ij}|>3.82\) on the two relevant cuts. Restricting the affine part to each signed half and adding the absolute sum of the tail and the stated errors gives absolute coordinates below 7.2,3.4 for the first pair and above 9.9,6 for the second. Hence the two density sums are respectively above .09161 and below .05008. For eleven panels the first four affine speeds \(s_i\) lie in \((1,1.153)\), and \(1.00493(.057)+.00025=.05753101<.0576\). The first pair has modulus below 3.4 and the next above 9.9. The sums are above .12663 and below .02248.

### Coverage and masses in the nine-panel comparison

For \(\beta\ge.057\) the matched phase satisfies \(.05<b<3.38\), and \(b>1.644\), hence \(b^2>2.7\), for a short wing. Use the individual projected switch errors before rounding and enlarge by \(.006\sup|Q_i'|\) to obtain \(r_i\). For shared endpoints put \(r_i=0\). BeforeBudget.log gives
\[
 \max r_i<.031505<.036,\qquad
 \max r_i(|Q_i|+r_i)<.702964<.72 .
\]
The sum of each moving mean discrepancy and the centered action **interval** places every action within .207496 of its moving constant \(C_i\). The separate mean discrepancies are also below .21. Each long endpoint exceeds the last trial endpoint by more than .250374. Indeed the test subtracts the last trial endpoint minus \(u_4\) from \(T-u_4\). The prior switch lies before the trial endpoint by the length and switch bounds. The short endpoint \(z\) has \(z-u_3>3.68\). All nine trial lengths exceed 6.5756 and the trial action radii are below .124 by the coefficient sums in Transfer.py.

Move each boundary linearly to its matching position, including any shared new boundary. Every intermediate length is above 6. For a cell \([s,t]\) the absolute derivative of log mass is bounded by the faster endpoint speed times
\(K(s,t)=(\gamma(s)+\gamma(t))/(G(t)-G(s))\).
At fixed length \(K\) increases with absolute midpoint. In fact \(25\partial_c\log K\) is the cell mean minus the endpoint-density-weighted mean. Pairing points at distance \(y\) about \(c\ge0\) gives the decreasing mean \(c-y\tanh(cy/25)\). For either endpoint \(x\), take the outward interval and shorten it to get \(K(s,t)\le K(|x|,|x|+6)\). For \(x>0\), integrating \(-\gamma'\) shows
\[
 \frac{K(x,x+6)}x=\frac{1+\mu(x)/x}{25}\frac{1+\rho_x}{1-\rho_x},
 \quad \rho_x=e^{-6(x+3)/25},\quad
 \mu(x)=\mathbb E[X-x\mid x<X<x+6].
\]
The excess mean decreases by exponential tilting and \(\mu(x)\le25/x\). Hence \(K(s,t)\le K(20,26)\max(1,|x|/20)\), where \(K(20,26)<.86\). The weighted endpoint speed is at most \(\max(.036,.72/20)=.036\). Integrating gives absolute log ratio below .031 and relative error below .032. This applies after filling the short wing, with the inserted switch fixed at its trial position. It concerns source mass alone.

## Short completion with no trace-distance estimate

Write \(r_2,r,R\) for the last three right trial boundaries and \(C_3,c\) for the last two reference levels. Direct coefficient bounds on [1.64,3.38] give
\[
 26<r<28.2,\quad 7<r-r_2<7.6,\quad R-r>6,\quad
 0<c-r<4.1,\quad r-C_3<3.92,\quad 7.61<c-C_3<8.16 .
\]
Trim at \(t=\min(z,r)\) and continue the inward trace constantly up to \(r\). The previous physical switch is below \(r\), and \(0\le r-t<.5\) by \(z-u_3>3.68\) and \(|u_3-C_3|<.21\). The inward trace is a minimizing action at \(t\) even if \(z\) was an artificial endpoint. On the opposite wing discard the source ray beyond the trial endpoint. Put \(N=q(r)\), \(A=q(r)-q(R)\).

**Continuation and deletion.** Keep the unrestricted estimator. For each fixed action, the square root of cost divided by \(a\) is 1-Lipschitz in the state, by the triangle inequality in two dimensions. Its infimum has the same property. Put \(b_*=\max(\sqrt{H(t)/a},r-t)\) and \(v=x-t\). On \(t\le x\le r\) the excess of the continued action over the optimum is at most \(4ab_*v\). Indeed for \(s=\sqrt{H(t)/a}\) it is bounded by \(a[(s+v)^2-(s-v)_+^2]\), using \(s,v\le b_*\) when \(s<v\). On \(x>r\) the discarded cost is at least \(a(b_*-v)_+^2\), since the bound is zero there if \(b_*=r-t\).

By increasing hazard \(q(t)/N\le q(27.7)/q(28.2)<1.8\). The density decreases, so \(r_0=N^{-1}\int_t^r v\,dG\le.25(q(t)/N-1)<.2\). Also \(\bar v=\mathbb E[v\mid X>r]<.5+25/26<1.5\). Jensen's inequality and maximization over \(b_*\) give
\[
 \Delta J\le aN[4b_*r_0-(b_*-\bar v)_+^2]
 \le 4aN r_0(\bar v+r_0)<.0544N.
\]
Refitting the estimator on the prefix through \(r\) can only reduce this amount.

**New group.** Set the action equal to \(c\) on \((r,R)\). For \(W=X-r\) conditional on \(X>r\), hazard above 1 gives \(\mathbb E W^2<2\). Gaussian integration by parts gives \(\mathbb E W^2+r\mathbb E W=25\), so \(\mathbb E W>23/28.2>.8\). Extend the movement integral to the entire right ray and maximize the convex quadratic at \(c-r=0,4.1\). Thus the new control cost is below
\(aN\max(2,4.1^2-2(4.1)(.8)+2)=.49N\).

Let \(p=\sum p_i\) be the prefix observation density split into blocks with original masses \(M_i\), \(p_c=A\phi(\cdot-c)\), and \(g_p\) the prefix MMSE estimator. The new population alone has zero estimation error. Completing the square at each observation gives the exact increase after refitting,
\[
 \int\frac{pp_c}{p+p_c}(c-g_p)^2 .
\]
If \(h_i\le c-V\le D_i\) in block \(i\), Jensen's inequality bounds the integrand by \(\sum D_i^2p_i p_c/(p_i+p_c)\). Split at \(c-s_i\) using \(p_i\) above and \(p_c\) below. The charge per block is at most
\[
 D_i^2[M_i Q(h_i-s_i)+A Q(s_i)]
\]
with \(Q\) standard normal survival. For the preceding group and all earlier groups take \((h_i,D_i,s_i)=(7.4,8.4,2.6),(13,66,5)\), respectively. These follow from the .21 band, the last gap in (7.61,8.16) and all adjacent reference gaps in (6.5,8.2). On the preceding group the mass bound and increasing hazard give
\[
 M_i/N\le1.032q(r-7.6)/q(r)\le1.032q(20.6)/q(28.2)<e^8.
\]
The other mass is at most one. Since \(8\cdot10^{-9}<N<10^{-7}\) and \(A\le N\), the two charges are below .50 and .002 times \(N\), by Transfer.py. Therefore the total increase is below
\[
 (.0544+.49+.50+.002)N=1.0464N<1.05\cdot10^{-7}.
\]
This proof uses the original minimizer up to refitting the prefix. The inserted switch has no role in the pressure equations.

The stronger signed estimate in Localization §2.3 also passes. For the Gaussian identity case \(s\ge t-S(t-)>3.25\) follows from the .21 band and the two alternatives \(3.68-2(.21)\), \(7.61-4.1-.21\). Thus \(b_*=s\) and the decreasing quadratic above gives \(\Delta J/(aN)<.81(3.25)-(3.25-1.5)^2=-.43\). The written looser overlap estimates .52 and .002 then still give a net increase below \(N\). The unsigned estimate suffices for the value route.

## The contradiction and the inner conclusion

For each matched comparison let \(I\) be the trial interval, \(m_i,n_i\) the trial and comparison masses, \(\Delta_j\) the action jumps of the trial and \(f_j\) the signed cumulative-rank errors. Write
\[
 \mathcal D=\sum_j a\Delta_j f_j^2/\gamma(Q_j),\qquad
 \|\xi\|_n^2=\sum_i n_i\mathbb E_i\xi^2
\]
for the boundary penalty and the action displacement at matched conditional ranks. The constructed nine-group comparison is bounded. The mass and action conditions above permit the fixed-trial tangent estimate. Its rank correction \(.48\Pi^2\) vanishes exactly at the common match. The two linear terms are bounded in absolute value by \(\rho_R\sqrt{\mathcal D}\) and \(\sqrt{1.032}\|F_b\|\|\xi\|_n\), using Cauchy–Schwarz and \(n_i/m_i\le1.032\). Young's inequality consumes .008 of the coefficient .088 and .00075 of .001, respectively. Its charges are \(\rho_R^2/(4\cdot.008)=31.25\rho_R^2\) and \(1.032\|F_b\|^2/(4\cdot.00075)=344\|F_b\|^2\), covered by 345. Thus for \(\underline J_9=J_I(T_b)-31.25\rho_R^2-345\|F_b\|^2\),
\[
 \underline J_9+.08\mathcal D+.00025\|\xi\|_n^2
 \le J_I(S_I)\le J_*+\mathbf 1_{\rm short}1.05\cdot10^{-7}.
\]
On two long wings the upper inequality simply discards two nonnegative ray costs at the original estimator and then refits on \(I\).

For clarity, the numerical price step uses evenness of the corrected trial and the 65 nodes of Appendix F with \(B=3.38,\ \rho=1.615\), source and observation orders 29. For the Chebyshev interpolant \(P(t)\), \(t=2(b/B)^2-1\), the tail is bounded by \(4M\rho^{-130}/(1-\rho^{-2})\) by analytic coefficient decay and aliasing, where \(M=3\cdot10^{14}\) bounds the analytic continuation on the ellipse. The nodal contribution is bounded by \(130d\) for node error \(d=10^{-15}\) by summing the absolute cosine weights. The replay gives a common nodal error below \(3.203\cdot10^{-16}\). The total interpolation error is below \(1.816\cdot10^{-12}\). The derivative estimate \(-4c_2-\sum_{j\ge3} j^2(j^2-1)|c_j|/3>8.6\cdot10^{-8}\) proves concavity. At .05 and 3.38 the endpoint lower margins over \(U\), including the interpolation error, exceed \(5.3069\cdot10^{-11}\) and \(4.5611\cdot10^{-7}\). Taking the chord therefore gives
\[
 \underline J_9>U+5\cdot10^{-11}+3.98\cdot10^{-8}(b^2-.05^2).
\]
For two long wings this already contradicts \(J_*\le U\). For a short wing the excess at \(b^2=2.7\), less the whole completion charge, is \(2.4105\cdot10^{-9}>0\). Thus \(\beta\ge.057\) is impossible.

Now use the eleven-panel row. The eight projected errors on the two wings at the reference phase are bounded respectively by
\((.000171,.000328,.000504,.002147)\),
inside \((.0002,.0004,.0006,.0023)\). Motion by .00025 times each speed keeps every switch error below .0026. The central enclosure puts every measured action within .160 of its zero-phase reference level translated by the signed phase. At \(|b|\le.060\), replacing this translated level by the moving constant coefficient costs less than .012. This proves the claim.

### Inputs passed to the outer-end argument

The following bounds hold on **each** wing at this point. They use neither the later switch identification nor the eleven-panel budget. Here \(Q_4\) is the affine eleven-panel boundary in outward coordinates.

| Quantity | Enclosure |
|---|---|
| \(t_3,\ u_4,\ T,\ \alpha=T-u_4\) | (24.10,24.25), (27.75,27.90), (31.66,32.52), (3.946,4.611) |
| \(u_4-t_3,\ u_4-\sup V_3,\ e_g(u_4)\) | (3.653,3.661), \(>7.3105,\ <.079\) |
| \(u_4-(Q_4(ob)-4.1464)\) | absolute value below .005 |
| \(V_4-u_4,\ m_2,\ m_3,\ m_4\) | (−.030,.240), (.000808,.000850), (.000040,.000048), (0,.000008) |
| Pair pressure, outer-site price to pressure ratio, outgoing gain, separate cost | (.2152,.2164), (.3586,.3605), (.03112,.03212), below .00042 |
| Initial price residual | absolute value below .0017 |

The reconstructed ranges for \(\alpha\) extend from about 3.95 to 4.61, spanning 4.209 on both wings. The trial fit supplies no assertion that \(T\) is a switch. The next proof must first establish the actual fourth departures and the fifth groups through the proposed comparison endpoints. Only after applying the eleven-panel comparison and its budget may one impose the sharpened small-phase restrictions. BeforeBudget.py excludes the routines performing those later restrictions and still proves the table. This is the end of the implication audited here.

### Independent calculation of the initial price

There is a short way to pass the last numerical input without calling the later log-ratio routine. Denote \(u=u_4,\ \Delta=u-t_3,\ z=T-u,\ M=q(t_3)-q(T)\). By increasing hazard the ratio \(q(u+z)/q(u-\Delta)\) decreases in all three arguments. Hence
\[
 \frac{q(T)}{M}\le
 \frac{q(27.75+3.946)}{q(27.75-3.653)-q(27.75+3.946)}
 <.000160426 .
\]
For \(\zeta=4.1464\), the ratio \(q(u-\Delta)/q(u+\zeta)\) increases in \(u,\Delta\). Subtracting \(\log(1+q(T)/M)\) from its logarithm gives
\[
 -.026920<\log(M/q(u+\zeta))-9.0255<.026826.
\]
Replacing \(\zeta\) by 4.15 in the uncentered log ratio gives bounds 8.99 and 9.07.

For the price write \(c=.08,\ \tau=.219,\ P_T=H(T)-az^2\). From L63 the inward limit improves the cost of \(u\) by \(a\sigma_0(T-\bar x)^2\), where \(\bar x\) is the fourth conditional state mean. Its force gives \(c(u-\bar x)=H_3-N_0\), with the sender term plus remote error bounded by
\(|N_0|\le c(6.35)(.00017)+2\cdot10^{-7}<.000087\).
The mean risk is \(H_3\rho_0+v_0+\epsilon_0\) with \(|\epsilon_0|\le10^{-7}\), giving the table's upper bound. Thus
\[
 P_T-.0185+c\tau(z-\zeta)=H_3\rho_0+v_0+\epsilon_0-.0185+c\tau(z-\zeta)
   -a\sigma_0[z+(H_3-N_0)/c]^2 .
\]
It increases in \(H_3\) because \(\rho_0>\sigma_0[z+(H_3-N_0)/c]\), increases in \(\rho_0,v_0,\epsilon_0,N_0\) and decreases in \(\sigma_0\). At the lower corner use the smaller of the two \(z\) endpoint values by concavity. At the upper corner use the projection onto [3.946,4.611] of \(\tau/\sigma_0-(H_3-N_0)/c\). Transfer.py checks the result over exact rationals. The residual lies in (−.001695744,.001561355), with \(.00824<P_T<.025\). This only uses the inward one-sided limit at \(T\).
