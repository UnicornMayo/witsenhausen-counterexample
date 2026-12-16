# Why the observation noise beyond five standard deviations matters

**13 December 2026 · Continuous Gaussian benchmark**

One fixed pair of controllers gives both displays below. The sender is the degree-18 trial with the affine extensions specified in [the feasible comparison](I67/Thirteen.pdf). The receiver in both rows is its full Bayes posterior. The rows differ only in which samples contribute to the integral.

| Evaluation | Certified enclosure for this pair |
|---|---|
| Entire Gaussian law | \(0.166922310095540647682618268095948<J<0.166922310095540647682618268095951\) |
| Five standard deviations in each integration variable | \(0.16689720<J_{\rm box}<0.16689732\) |

The second row rounds to .166897. The omitted noise alone, through eight standard deviations and with the source still in the box, costs over .000024866. On this event the conditional root mean square estimation error lies between 6.5 and 6.7, as follows by dividing the first entry in the table of omitted costs by \((1-2Q(5))\,2(Q(5)-Q(8))\) and taking square roots. This test concerns the feasible design alone and is independent of every proposed lower bound.

## What the comparison explains

[Tseng and Tang, CDC 2017, Section IV and Tables I–II](https://people.ece.cornell.edu/atang/pub/17/CDC17.pdf#page=4) report .166897 at \(k=.2,\ \sigma=5\) using a finite representation. [Tseng, ACC 2020, Fig. 5](https://arxiv.org/pdf/1908.04489#page=6) reports the same number. In the later public code, the [cost and probability weights](https://raw.githubusercontent.com/shih-hao-tseng/UCP-Solver/master/single_threaded/sources/witsenhausen.cpp) charge movement on the source grid and estimation error on the product of that grid and a scaled noise grid. The [example configuration](https://raw.githubusercontent.com/shih-hao-tseng/UCP-Solver/master/single_threaded/main/main_witsenhausen.cpp) uses a range of 25. With the benchmark scales the integration spans five standard deviations in each variable. Our calculation uses the continuous analogue of this restriction without renormalizing or refitting. The resulting change is large enough to explain the discrepancy. We have neither recovered the historical controllers nor reproduced the original runs. The precise cause of the published number remains unverified.

## Proof and replay

Use \(X\sim N(0,25)\), \(Z\sim N(0,1)\) independent, \(S=T_0(X)\), \(g(y)=\mathbb E[S\mid S+Z=y]\), \(U=(S-X)^2/25\) and \(V=(S-g(S+Z))^2\). Define
\[
 J_{\rm box}=\mathbb E[U;|X|\le25]+\mathbb E[V; |X|\le25,\ |Z|\le5].
\]
The trial is odd, so the error splits on disjoint events as
\[
 J-J_{\rm box}=2\mathbb E[V;|X|\le25,\ Z>5]+2\mathbb E[U+V;X>25].
\]
Only the trial is assumed odd. No symmetry of an optimizer is used.

The [full cost calculation](../checks/whole.py) checks the first row. The [truncation calculation](../checks/truncation.py) uses those two endpoints and the same [trial coefficients](../checks/proof/I67/data/base.json). Both use the exterior shifts in the file with slope \(2\cdot10^{-11}\) measured from the respective outer cuts. This slope replaces the zero slope in the file. All decimal coefficients are exact. The truncation calculation checks oddness by rational arithmetic and evaluates the bounds below by 256-bit ball arithmetic. Write \(\phi\) and \(Q\) for the standard normal density and survival function.

### The posterior on a mesh

At \(y=k/32\), \(0\le k\le1440\), compute
\[
 G_j(y)=\int_{\mathbb R}\frac{\phi(x/5)}5\,\phi(y-T_0(x))(T_0(x)-y)^j\,dx,
 \qquad j=0,1 .
\]
Then \(g(y)=y+G_1(y)/G_0(y)\). We give a common absolute error bound for both integrals before division.

On each of the 21 panels covering \([-120,120]\), write \(T_0=\sum c_iP_i(u)\) in the Legendre basis with \(u\) varying from \(-1\) to \(1\). The checker compares both traces at each cut and verifies \(c_1>\sum_{i>1}i(i+1)|c_i|/2\). This proves strict increase because \(\max_{[-1,1]}|P_i'|=i(i+1)/2\). It also checks that the panel length is below 40 and
\[
 |c_0|<88,\qquad \sum_{i>0}|c_i|2^i<1,\qquad \sum_{i>0}|c_i|<.2 .
\]

**Source quadrature.** On the Bernstein ellipse \(u=(w+w^{-1})/2\), \(|w|=2\), we have \(|P_i(u)|\le 2^i\). Indeed, the coefficient of \(r^i\) in
\((1-wr)^{-1/2}(1-r/w)^{-1/2}\) is \(P_i(u)\). Its Laurent coefficients in \(w\) are nonnegative, sum to one at \(w=1\), and have exponents between \(-i\) and \(i\). Hence \(|T_0-c_0|<1\) on the ellipse. The imaginary part of \(x\) has modulus at most \(20(2-1/2)/2=15\). For \(|y|\le45\) the modulus of either integrand is bounded by
\[
 134\exp(15^2/50+1/2)/(10\pi)<10^3 .
\]
Cauchy's estimate on the same circle bounds the Chebyshev coefficients of positive order \(i\) by \(2\cdot10^3\,2^{-i}\). Truncation at degree 383 thus has uniform error at most \(2\cdot10^3\,2^{-383}\). The 192-point Gauss–Legendre rule has positive weights and integrates this polynomial exactly. The integral and the rule each incur at most the panel length times the uniform error. Summing over the panels gives an error of at most \(4\cdot240\cdot10^3\,2^{-383}\).

**Gaussian kernel.** At a real quadrature node put \(v=T_0-c_0\), \(t=y-c_0\). For \(|t|\le28\), use
\[
 \phi(t-v)=e^{-t^2/2}\phi(v)e^{tv},\qquad
 \left|e^{tv}-\sum_{i=0}^{94}\frac{(tv)^i}{i!}\right|
 \le A:=e^{5.6}\frac{5.6^{95}}{95!}<10^{-63}.
\]
Here \(|v|<.2\) and \(|v-t|<29\). For \(|t|>28\) the checker may omit the panel, since both \(\phi(t-v)\) and \(|t-v|\phi(t-v)\) are at most \(28\phi(27.8)\). The integer used to locate the panel center differs from \(32c_0\) by less than two units, so the search with two extra mesh points on each side includes all required terms. The sum of the source quadrature weights including the source density is at most \(240\phi(0)/5<20\). For \(|x|>120\), the two real kernels have modulus at most one. The checker therefore verifies the joint error budget
\[
 4\cdot240\cdot10^3\,2^{-383}
 +20\bigl(29A+28\phi(27.8)\bigr)+2Q(24)<10^{-45}.
\]
Enlarge both computed moments by \(\pm10^{-45}\) before taking the ratio. Every enlarged denominator exceeds \(3.47\cdot10^{-18}\). Oddness gives the values at negative mesh points.

### Integrating the omitted events

For a source subinterval within one panel let \([s_l,s_h]\) enclose its action range and let \(z_l,z_h\) be successive noise endpoints. Round \(s_l+z_l\) down and \(s_h+z_h\) up to the posterior grid, obtaining \(y_l,y_h\). Since \(g'(y)=\operatorname{Var}(S\mid S+Z=y)\ge0\),
\[
 s_l-g(y_h)\le S-g(S+Z)\le s_h-g(y_l).
\]
Square this interval and weight it by the product of the two Gaussian cell probabilities. Use noise spacing \(1/8\), splitting each intersected source panel uniformly into 24 or 192 intervals respectively in the two integrals. Bound movement by the source and action endpoints.

| Term including reflected side | Lower and upper in units of \(10^{-6}\) |
|---|---|
| \(V,\ \lvert X\rvert\le25,\ 5<\lvert Z\rvert\le8\) | 24.86669 to 24.94782 |
| \(U,\ 25<\lvert X\rvert\le39.5\) | .10015 to .10358 |
| \(V,\ 25<\lvert X\rvert\le39.5,\ \lvert Z\rvert\le8\) | .03036 to .05478 |
| Remaining integrals | 0 to .000150 |

To bound the remaining integrals, the checker uses \(|T_0|\le\sum_i|c_i|\) on each real panel to verify \(|T_0(x)|\le |x|+6\), which extends to the affine tails by their slopes. Thus \(\|S\|_2\le 11\). The posterior weights the prior by a decreasing function of \((S-y)^2\), so the posterior mean of this square cannot exceed its prior mean. Jensen's inequality gives
\[
 |g(y)|\le |y|+\|S-y\|_2\le 2|y|+11.
\]
For \(|X|\le39.5\) the checker verifies \(|S|<37\) from the action endpoints, so \(|Z|\le8\) keeps the observation in the mesh range. The noise tail there is bounded by integrating \((122+2|Z|)^2\) on the respective omitted halves. Beyond source modulus 39.5 use \((2|X|+6)^2/25+2(3|X|+29)^2+8\) after averaging over the noise. All these integrals use only the first two Gaussian tail moments. The resulting loss is between .000024997 and .000025107.

## A separate consistency check

[Lu and Li, Appendix E.2](https://arxiv.org/pdf/2610.25853v2#page=21) discuss the entries for \(k=2,2.5\) and the resolution of discretized costs. For an explicit check let \(c=1-1/(676k^2)\), \(b=25c^2/(1+25c^2)\), \(S=cX,\ g(y)=by\), and put \(p=1-2Q(5)\), \(q=p-10\phi(5)\). The box value is exactly
\[
 q\,[25k^2(c-1)^2+p b].
\]
This follows by independence and the zero truncated first moments. For \(k=2,2.5,3,4,5,6,7,8\), truncating this expression after six decimal places reproduces all eight printed entries in [Table II](https://people.ece.cornell.edu/atang/pub/17/CDC17.pdf#page=5). No linear optimality theorem is needed for this comparison.

For completeness, a direct full-law bound already rules out the printed value .961522 as a continuous cost at \(k=8\). Set \(\beta=25/26,\ d=\|S-X\|_2,\ Y=S+Z\). Conditioning on \(X\) and using convexity of relative entropy gives \(D(P_{X,Y}\|P_{X,X+Z})\le d^2/2\), with equality for a deterministic sender. In the reverse conditioning the reference posterior is \(N(\beta y,\beta)\). The entropy chain rule and the Gaussian entropy bound for a specified mean give
\(\|\mathbb E[X\mid Y]-\beta Y\|_2\le\sqrt{\beta}\,d\).
The latter bound follows by comparing to the Gaussian with the shifted mean and unchanged variance. Thus fitting the true posterior instead of \(\beta Y\) saves at most \((1+\sqrt{\beta})^2d^2\). Expanding the frozen cost and using \(\|X\|_2=5\) proves
\[
 J\ge\beta-\frac{10}{676}d+60d^2
 \ge\frac{25}{26}-\frac{25}{676^2\cdot60}>.96153754 .
\]
This argument concerns the large movement penalty. It makes no assertion about the optimal value at \(k=.2\).
