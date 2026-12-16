# Why a passing draw exists

References are relative to `retained/` at revision 3479729. I denotes `proof/Ordinary-lower/I62/Entrance.pdf`. I use I §§1–3.1 with `Localization.tex` 29–120 and `Entry.tex` 339–589. The caps and increment radii in the latter files supersede the original table. No conditional recovery from I §3.2 is needed.

## Population and sites

A bounded-cost sequence has bounded action second moments. Pass to a weak limit of the joint laws. Movement is lower semicontinuous, as is the optimized estimation cost by Fatou applied to the nonnegative integrand \(M_2-M_1^2/M_0\), where \(M_j(y)=\int s^j\phi(y-s)\,d\nu(s)\) for the action law \(\nu\). At each \(y\) these are continuous under weak convergence by boundedness of the kernels and \(M_0>0\). The increasing rearrangement of the limit coupling maximizes the cross moment, first for bounded variables by integrating upper-tail probabilities, then in \(L^2\). The atomless source implements it. Thus an unrestricted minimum exists.

For **any** minimizer the positive observation density fixes the posterior report \(g\) almost everywhere, hence all the risks \(e(s)\). The sender is almost surely a contact for that report, since otherwise a rational alternative improves a set of positive measure. The order argument in [initial.md](initial.md) also makes a randomized minimizing coupling deterministic almost surely. Distinct nontrivial tie intervals in action space have disjoint interiors and there are only countably many. Changing an entire source suffix and refitting is an admissible comparison at every real cut. Nothing in this step imposes symmetry, a support cutoff, or a branch count.

Select one site per component of \(\{e\le.34\}\), used or unused. Keep every site in \([-24,24]\), in order, and integrate over \([-20,20]\). Type A has center error at most .11, inward tilted site \(z\), and masked mark \(\xi\). Type C has site at the center, mark equal to its full risk. Use the prices \(A_z\) of I pp. 2–4. [mask.md](mask.md) proves their local applicability with the two independent calculations in [mask.py](mask.py) and [initial.py](initial.py). At a contact within distance 2 of a site the cost dominates \(\min(.48,A_z)\). The uniform floors are \(>-.005\) everywhere, \(>.42\) past offset 3.50 and \(>.48\) from 4. For A use \(\ell_\xi(h)\le.00183 h^2\), by \(u^4\le u^2/16\) and square completion. The C floors are checked at all knots.

On an interval of the ordered sites use the minimum of its incident prices and cap. A contact in an omitted component costs at least .48 by its own site. For cost below .48 and distance greater than 2 from each incident site the contact cannot be separated from the source by an endpoint. Indeed, if its error exceeds .34 the cost would exceed \(.34+4a\). Otherwise its different component forces distance greater than 3.60 to that endpoint, with movement already greater than .48. A contact inside the interval and remote from the incident sites has error above .34 by consecutiveness and the diameter bound. This handles wings and the empty list too.

## Caps and panels

For drawn labels \(n,m\), put \(j_n=\mathbf1_{n>16}+\mathbf1_{n>20}\), \(K=180-6(j_n+j_m)\). Each site risk is at most \(.124+.108j_n\) at every available label. Freeze a true gap's cap at .48 if any possible draw has gap index below \(K\), otherwise .34. Use .34 on wings. A high possibility implies true length less than \(K/20\) for that label pair. At a remote intervening contact project the common report onto the two adjacent intervals. One projected error at that middle action is zero pointwise. If a binary bound is at least .82, subtracting one site error suffices. Otherwise summing the two linear bounds and subtracting both endpoint risks gives at least \(3.72-.36 K/20-.108(j_n+j_m)=.48\). This establishes the true caps.

At a low end with \(n\le20\) and source offset \(1\le h\le4\), set \(v=(R_n-d)_+\), \(w=(R_n-h)_+\) for action offset \(d\) and the radius in Entry 420–430. The remote action pays at least \(.34+\min(.14,.15v)\) by the single masked or unmasked binary test. Movement pays at least \(a(v-w)^2\). Clipping both arguments at \(\sqrt{.14/a}\) and using \(.15^2\ge4a(.14)\) proves the increment
\[
 \left[\min\{.14,a w^2,A_z(x)-.34\}\right]_+ .
\]
The site price accounts for a local contact. The opposite site is at least 4 away because \(K\ge162\) and both actual and rounded lengths exceed 8. The increments fit without overlap. If the true cap is high and the drawn cap is low, the rounded cap drop pays the whole rounded increment. On an always-low interval use the original increment. The panel estimate is valid in either coordinate system. At a rounded vertex \(i\) and oriented offset panel \([t,t+1]/80\) use the Gaussian density at absolute coordinate \((4+\max|4i\pm(t,t+1)|)/80\), with the sign fixed by orientation. The four extra units cover translation between the true and rounded site. Drop panels beyond the source core. The right endpoint bounds the radius term below and the left bounds squared displacement below. Minimize the mark and C coefficient over both incident steps. For A use the largest incident loss at argument \(\min(432,|\pm t+80\tau(i/20)|+2)/80\). The two units cover variation in tilt and offset. These are the integer operations in the earlier audit's ordered.cpp, vertex::build.

The capped base is concave in the unrounded marks within their individual cells. After choosing a minimizing price, the price minus \(az^2\) is concave in site location on the rounding cell since \(\tau\) is affine there. If the site crosses the source it stays active throughout that cell by the .31 intercept and opposite-site floor .42. There is thus just one location interpolation cost \(a/(4\cdot20^2)\). The identical argument in the source coordinate pays \(a/(4\cdot80^2)\) once at the final grid. Rounding the hat masses down adds at most \(.005(1-1562399401/1562500000)\). The sum is .0000268844168. No panel is charged a second time in the base.

## Credits for one report

With the positive bilinear weights \(w_i\) of I p. 6, adjacent masked densities \(U_i=w_i\rho(\cdot-z_i)\phi(\cdot-z_i)\) give the credit \(B_i=(z_{i+1}-z_i)^2\int H(U_i,U_{i+1})\). Projecting on adjacent intervals gives \(\sum B_i\le\sum w_i\xi_i\) for the common receiver, pointwise before integration. In particular adding **credits minus products** is a lower correction. A full C mark covers the masked cost. The projections for endpoint prices and for credits need no mutual disjointness, as the aggregate correction is nonpositive on its own.

Fix the marks after their draw. A common location threshold makes the gap take only the adjacent step counts with the correct mean. Conditional averaging of the two weights at each gap raises the credit by concavity. Linear interpolation between those two pairs restores the weights at the original locations. In midpoint coordinates use each mask's pointwise infimum over the gap cell. This lowers the original price, while the eroded endpoint masks with argument \((|y\pm d/2|-.025)_+\) are no larger than those infima. The direction follows from monotonicity of the mask. Thus the only possible chord excess to pay is for smooth fixed masks and linearly varying weights.

For clarity, put \(X=uA\phi(y+d/2)\), \(Y=vB\phi(y-d/2)\), \(p=Y/(X+Y)\), \(h=2/d-d/4\), \(\beta=u'/u,\chi=v'/v\). Twice differentiating \(I=d^2H(X,Y)\) gives
\[
 \frac{I''}{I}=h^2-2/d^2-1/4+2h[p(\beta-y/2)+(1-p)(\chi+y/2)]
 +y^2/4+y[(1-p)\chi-p\beta]-2p(1-p)(\beta-\chi-y)^2 .
\]
For rounded gap \(k\), use \(l=(k-1)/20,\ D=(k+1)/20,\ s=D/4-2/D,\ c=(s^2-2/D^2-1/4)_+\). Bound the logarithmic weight slopes by the largest incident ratio \(r=20|\Delta w|/\min w\) at either end. The right side is at most \(c+s|y|+y^2/4+(2s+|y|)r\). Increase \(I\) to its unmasked value, integrate the hyperbolic secant (\(2\pi/d\)), and use the Gaussian maxima \(1,.61,.74\) for powers 0–2. As \(d e^{-d^2/8}\) decreases here, the chord excess is bounded by
\[
 \sqrt{\pi/2}\,l e^{-l^2/8}\sqrt{UV}
 [c+.61s+.185+(2s+.61)r]/3200 ,
\]
where \(U,V\) are the endpoint weight maxima. Both rounded choices cover the cell. At 180 one still pays the debit but may discard the credit. Above that both possible credits are discarded. The calculation uses the larger original charge, so no eigenvalue improvement is needed.

Finally average over marks by concavity at fixed true sites. For the negative vertex product, the excess is minus the covariance, bounded by the largest incident \(|\Delta w|\Delta\xi/4\). Averaging the vertex charges over rounded location covers the unrounded one by convexity of absolute value. No conditional recovery is used.

## Conclusion

The resulting expected net path charge, **after** the single allowance, is at most \(J_*\). The earlier audit checked all 34,205 integer inputs, including all 7,957 positive masked credit entries by direct integration, and ran an independent all-edge recursion. The cheapest failing draw costs .166934107857570737 after the same allowance. A feasible cost below .166923 therefore forces a passing draw of positive probability for each minimizer. This step does not identify a physical strategy from the optimizing graph path. See [ordering/ordering.md](ordering/ordering.md) for the independent integer calculation and [initial.md](initial.md) for removal of the rounding.

