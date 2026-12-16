# The Early comparison at an actual cut

This note checks the occupation and spacing implication independently of the earlier K75 and Coordinator 73 comparisons. References to E are to `retained/proof/Ordinary-lower/H63/Early.tex` and references to S are to `retained/checks/SuccessorEarly.py`. The trial uses a **single** action and refits the full receiver. The two estimates are alternatives. We never add the savings or use a hypothetical optimum at a perturbed cut.

## Match and prefix

E 23–49, 83–137. Let \(q\) denote the survival function of the source, \(N=q(T)\), \(T=y+r\), and \(I=(y-c,T)\). The actual branch is increasing through \((y,y)\), .047-Lipschitz, with width at most .386 and lower trace at least \(y-.201\). It has an incoming support gap at least 4.92. Later actions exceed \(y+4.53\). Here \(c\in[2.08,4.36]\), \(r\in[2.75,R_*]\), and
\[
 (R_*,D_*)=(4.15,8.06)\quad(7.5<y\le15.2),\qquad
 (4.40,8.60)\quad(15.2<y\le23.3).
\]
At \(u=3.03+.19L\) solve \(b=g_I(b+u)\) for the branch report. This is a contraction into the action interval by the conditional variance bound \(.386^2/4\). Under that posterior, \(V=S-b\) has mean zero. Put \(\Lambda=\log(q(y-c)/N-1)\). The difference between \(\Lambda\) and the log likelihood ratio against \(N\phi(u)\) is
\[
 \log E_*e^{-uV+V^2/2}\in[0,E(L)],\qquad
 E(L)=.386^2((3.416+.19L)^2+1)/8 .
\]
For the upper bound integrate twice the second derivative of the log moment generating function, bounded by one quarter of the squared range. Increasing hazard gives the endpoint tests in `measure.txt`. Continuity gives a match \(L=\ell\) in \([\Lambda-E(\Lambda),\Lambda]\). The function \(L-E(L)\) increases on the domain. Thus the two log ranges are contained in \([1.49335,5.62078]\) and \([2.90897,8.52115]\). The matched conditional density of \(h=X-y\) is dominated in likelihood ratio order by the translated normal with location parameter \(x_0\) of E 109–110 on \([-2.08,R_*]\). Its positive first moment times .047 is below .05056 or .02848. Consequently \(-.201\le b-y\le.055\).

Use \(x=X-b=z+v,\ z=T-b,\ v=X-T,\ t=S-b\) on the suffix. Then \(t\ge4.40\). The full prefix observation density divided by \(N\) is \(p_0\), with own report \(g_0\). Set \(k_t=\phi(\cdot-b-t)\), \(\rho=\int p_0(g-g_0)^2\), and \(B_\alpha(t)=\int H(p_0,\alpha k_t)(b+t-g_0)^2\), where \(H(u,v)=uv/(u+v)\). Two least-squares completions give
\[
 \rho+\alpha e(b+t)\ge B_\alpha(t),\qquad
 \Delta/N=\rho+E_T[a(t-x)^2+e(b+t)-a(d-x)^2]-B_1(d),
\]
where \(d=\mathcal P(z+E_Tv,\ell)\) is E 51–59 and \(E_T\) conditions on \(X>T\). The first inequality tests the actual report on a virtual atom. The identity refits after changing **all** upper ranks to \(b+d\).

## Price estimates

E 138–253. Write \(f(t,L)=t^2\int H(e^L\phi(h),\phi(h-t))\,dh\). Under the matched posterior, \(R(a)=E_*e^{aV}\ge1\) and \(0\le(\log R)''<.0375\). Relative to \(e^\ell\phi(h)\) the branch density multiplier is \(R(h-u)\), its mean shift is \((\log R)'(h-u)\), and adding earlier actions can only lower the report. Reducing the density before estimating the square gives relative loss at most
\[
 .075[(1/2-u/t+L/t^2)_++4/(\pi t^2)],\qquad L=\ell-\log\alpha.
\]
Indeed the log odds variable \(U=t(h-t/2)-L\) has density proportional to \(e^{-(L+U)^2/(2t^2)}/(2\cosh(U/2))\). Removing the decreasing tilt then the symmetric damping bounds \(E U_+\) by \(4/\pi\). Corner tests in \(1/t,\ell\) give \(B_\alpha/\alpha\ge.986 f(t,L)\) through 9.12 when \(\alpha\ge e^{-.90}\), and \(B_1\ge.984 f(t,\ell)\) through 9.60.

For an upper bound split the prefix by Jensen and decrease each denominator. On the branch the ratio to \(f(d,\ell)\) is bounded by the expectation of \(\exp(.0375 H_A)\) in E 179–191. This follows by weighted geometric mean in the denominator and integrating the tilted variance with coefficient \(p(x-v)-2/d\) on \(0\le v\le x\) when \(x\ge0\). For negative \(x\) use the absolute derivative and quadratic bounds on the log transform. For fixed \(U,d\), the upper exponential is convex in \(A\), so only 0 and .52 matter. The two nonconstant exponential increments after bounding \(p x_-^2\) have disjoint supports. Dropping the symmetric damping for the negative increment is justified by conditioning on \(|U|\), since the negative sign probability increases with it. The remaining negative density is at most \(e^{-.347|U|}/\pi\). For the positive increment remove the decreasing tilt and complete the square as in E 209–225. Both endpoint bounds are below 1.0086.

For clarity, earlier actions lie at least \(j=d+4.92\) below the trial by the **incoming** gap. With \(C=1/N,\ h=j/2-\log C/j\), the supremum in E 229–239 is bounded for \(\zeta\le h\) by \(j^2 C e^{-j^2/2+j\zeta}\). The exponential majorant decreases in the distance \(s\ge j\) since its log derivative is \(2/s-s+\zeta<0\). For \(\zeta>h\) split at \(s_0=j+2(\zeta-h)\). Up to there use \(s_0^2\), beyond use the decreasing exponential majorant at \(s_0\), where \(C e^{-s_0^2/2+s_0\zeta}\le1\). Integration and Mills' inequality give the fee
\[
 U_{\rm earlier}=\phi(h)[(j^2+4)/h+j^2/(j-h)] .
\]
A smaller \(j\) can be used in the original supremum. For \(h,j-h>3\) this fee increases convexly in \(-\log N\) by differentiation. Thus \(B_1(d)\le1.009 f(d,\ell)+U_{\rm earlier}\), including the opposite wing.

## The two comparisons

E 255–313. For \(M=E_{s,L}(U+L)^2\le L^2+\pi^2\), Jensen gives
\[
 f(t,L)/f(s,L)\ge(t/s)\exp((s^2-t^2)/8+M(s^{-2}-t^{-2})/2).
\]
The right side supports the line \(1+k(s-t)\), \(k=s/4-1/s-M/s^3\), for \(t\ge4.4,\ K(L)\le s\le8.8\). I checked the left-end test in E 289–312. The log ratio to that line has zero value and derivative at \(s\), positive third derivative wherever the line is positive. Its second divided difference increases. At 4.4 the trapezoid bound on \(1/t\) costs less than \((s-4.4)^2/4\), whereas the logarithm of the line falls short of its linear term by more than that amount. The endpoint tests in S, function check_levels, use concavity of the lower comparison after \(k>s/4-.44\).

**Occupation, E 334–401.** For \(4.4\le t<9.12\) a risk below .17 implies membership in the first outward component \(\mathcal G\). The distance from \(y\) is in \((3.60,9.20)\). A skipped component, even unused, gives three risks totaling less than .68, in conflict with the projected binary bound \((94-8d)/30\) for total spacing \(d\). At an auxiliary node use \(\eta=(1-v/R)_+\), \(\alpha=E_T\eta\). Allocate \(\eta\rho/\alpha\) and add \((1-\eta)(.17-e)_+\mathbf1_{\mathcal G}\). With \(p=.17\) the near estimation part is at least \((1-\eta)p+.986\eta f(t,\ell-\log\alpha)\). Interpolating movement between \(z,z+R\) subtracts \(aR^2\eta(1-\eta)\). Dropping the second endpoint cost gives
\[
 p+a(R-v)_+^2+\eta h(\alpha)/\alpha,\quad
 h(\alpha)=\alpha[\inf_{4.4\le t\le9.12}(a(t-z)^2+.986 f(t,\ell-\log\alpha))-p-aR^2].
\]
The infimum is taken after scaling by \(\alpha>0\). Concavity of the harmonic price yields concavity of \(h\). The supporting line and a completed square supply the two lower ordinates. Lower the ordinate at the larger \(\alpha\) to their minimum. This makes the lower chord nonincreasing and no larger than \(.092\alpha\). Thus for \(t\ge9.12\) the alternative \(a(9.12-x)_+^2-.092\eta\) can pay the same additional interpolated term. It integrates to the chord. After subtracting \(av^2\) the minimum of the two alternatives is concave. The taper is positive-part affine, so its negative multiple has the needed sign.

**Spacing, E 403–483.** Assume all outward centers have translated position at least \(W=D_*+y-b\). Here allocate the constant \(\rho\). For risk at least .34 the supporting line at \(K(\ell)\), height \(>.3446\), pays \(.34+a(K-x)_+^2\) after movement. For smaller risk let \(j\ge W\) denote the component center. Jensen at \(W_0=D_*-.055\) and convexity of \(t e^{-t^2/8}\) there give the affine lower \(A_j=A_0-G(j-W_0)\) of E 405–439, vacuous past 9.60. The differential comparison with parameter 3 gives \(\delta=|t-j|<.91\). With parameter 3.30 and stationary initial derivative the positive sine kernel yields
\[
 \rho+e(b+t)\ge A_j+.282(1-\cos(\sqrt{3.30}\delta)_+).
\]
For negative cosine use either the differential comparison or minimality according as the center risk is below or above .335. The ratio, derivative and constant tests at .55 and .91 in S, function universal, give the lower \(\lambda\delta-\lambda^2/(4c_*)\) on the added term, with \(c_*^{-1}=1/.03655-1/a\) and \(0\le\lambda\le.427635\). Add the movement tangent and take \(\lambda=\max(G,2(.03655)(W-x))\), allowed since \(W-x\le5.85\). The remaining coefficient of \(j-W\) is nonnegative. This gives the second alternative \(P(x)\) of E 467–483. Take the minimum, without any occupation hypothesis at an auxiliary node.

## Interpolation and arithmetic

E 314–333, 485–808. Write \(S_0(T)=T+m(T)\) for the Gaussian conditional location mean. Increasing hazard gives submultiplicative excess survival and hence \(\operatorname{Var}_T(v)\le m^2\) by double integration. Thus \(m\) is convex by \(S_0''=S_0(m^2-\operatorname{Var}_T(v))/625\). For the common upper rank \(p\), the initial rank integral \(pS_0(q^{-1}(p q(T)))\) has derivative \(p m(q^{-1}(p q(T)))/m(T)\) in \(S_0(T)\), increasing by that convexity. At equal interpolated location mean and translated mean, the averaged node states minus actual ones have nonnegative initial integrals and zero total. Pairing with a nondecreasing function gives a nonpositive integral. Apply this to the supergradient of a concave state price minus twice the decreasing action. The factors are square integrable, so monotone step approximation suffices.

* For occupation apply the argument to movement less \(ax^2\), with the same physical action \(t(p)\) and marked loss at every node. Use each auxiliary taper at its own rank. Its normalization integrates to one, so averaging counts \(\rho\) exactly once.
* For spacing first take the offset chord with \(W-z\) fixed, then use concavity in state after subtracting \(ax^2\) with threshold fixed.
* At fixed radius and offset, a mixture of two excess laws with the intermediate mean dominates the intermediate law in convex order. The density ratio is a convex sum of exponentials with signs \(+,-,+\) relative to one. Subtract the secant through its two crossings. This justifies the mean chords and convexity of \(\alpha(m)\) used with the nonincreasing occupancy chord.
* The trial reward after cancellation is \(J(s)=2asd-ad^2-1.009f(d,\ell)\). Differentiation using the touching Jensen bound at \(d\) and log concavity gives E 585–623. The bracket decreases in \(\kappa\) by the endpoint check \(2h_-^2\kappa_->a\). The six Bernstein endpoint tests give upper second derivatives .035 and .030. Subtract half this bound times the variance of translated node means. Total variance separates the conditional excess, offset and adjacent-radius terms.
* For the odds reduction \(F(y,r)=-\log q(y+r)+\log q(y-4.36)\) is convex in \(S_0(y+r)\) at fixed \(y\), by derivative \(1/m\), and in \(y\) at fixed \(r\), by convex hazard. This gives \(1-\xi\ge D(u,v_y)\) as in E 555–584. The sign needed here follows from lowering the upper odds ordinate before taking running minima. Convexity of \(m\) gives \(w_k\le v_y\). No averaging over physical posteriors occurs.

I checked the integral deductions against S 275–318. For the occupation debit with a negative crossing intercept, the only possible shortfall is on \(0<h<\delta\) in E 704–729. Every initial integral of \((.092/R)h-ah^2\) is nonnegative there, so decreasing density preserves the bound. For spacing, lowering the intercept in the debit increases the positive part. The negative square in \(P\) is dropped only for that upper estimate. Beyond \(K\), \(P\) is decreasing and already below .34. The moment formulas follow by expanding the positive parts at the indicated roots.

I also checked the degree-16 uniform arithmetic in S 32–196 and H63 `Verification.md`. Symmetric Laurent products charge all discarded terms by absolute norm. Newton iterates are candidates checked by residuals using verified positive denominators. Integrating the Gaussian Taylor majorant twice and three times gives the two moving tail errors. For the half moments the Cayley expansion has coefficient bound \((k+j)!/(k!c^{j+1})\) by the Gaussian characteristic function and a unit modulus ratio. The geometric remainder is valid from term eight. The reciprocal polynomial of `binary_overlap.py` uses denominator 665858, so adding \(2/665856\) times each nonnegative half-moment lower bound covers its relative deficit before subtraction. The uniform error is added to every Bernstein coefficient. S 318–448 uses those lower coefficients as bounds, not point samples.

### Independent directed tests

`early_check.py` uses the archived one-variable lower lines and independently rebuilds the Gaussian means, odds chord, variance deductions and recombination. It evaluates the degree \((2,3,2)\) polynomial on a rational tensor grid, changes basis by interpolation, then subdivides the radius coordinate into 64 intervals using the quadratic polar form. No analytic vertex formula is used. The following numbers are rounded down.

| Center range | Charged occupation | Saving if spacing fails |
|---|---:|---:|
| \(7.5<y\le15.2\) | .00131334365 | .00432282708 |
| \(15.2<y\le23.3\) | .00099010289 | .00401245909 |

For an independent kernel test the script integrates
\((L+u)^j e^{-(L+u)^2/(2s^2)}/(2\cosh(u/2))\) for \(j=0,2\) on a half-unit lattice through \(|u|=64\). The horizontal edge integrals at imaginary parts \(\pm2.8\) are bounded by 30 and 2000 for \(5<s<9\), using \(|\cosh((x+ib)/2)|\ge\cos(b/2)\cosh(x/2)\). Translating the Fourier contour gives error at most \(2M/(\exp(4\pi b)-1)\) by summing nonzero modes of the periodized integrand. Exponential decay justifies the contour and the absolutely convergent Fourier series. The omitted lattice terms have a geometric bound. The total absolute error in each moment is below \(10^{-10}\). Joint log concavity covers all 728 rectangles surrounding \(K(L)\) from 1.25 to 8.53, giving \(.984f(K(L),L)>.3453392\). Separately all 120 trial samples agree with the archived enclosures for both price and logarithmic derivative. The sampled checks do not replace the uniform gain calculation.

The recombination and height are independent calculations. I rely on the reviewed archived arithmetic for the full-interval gain ordinates. The result is a computer-assisted proof under the usual directed arithmetic assumptions.

