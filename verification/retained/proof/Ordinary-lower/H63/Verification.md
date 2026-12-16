# Early trial with one log odds variable

Run checks/SuccessorEarly.py through the supervised project replay with assertions enabled. Inputs.md gives the order in which the physical hypotheses are used. The replacement and the full original report are fixed at the actual cut. The common source rank construction in Early.tex, Theorem 2.1, compares numerical bounds and charges the prefix exactly once.

## Full intervals and fixed evaluations

The departure radii range from 2.75 through 4.15 and 4.40 in the two rows. Use the two endpoints and the midpoint, with two offset endpoints and two conditional mean endpoints at each radius. Use the whole row interval \(L_-\le\ell\le L_+\) at all twelve nodes. Its normalized variable is \(\xi=(\ell-L_-)/(L_+-L_-)\). The physical radius is between two adjacent nodes. The code checks both adjacent pairs for every conditional location mean between the two node values. Thus no inversion is needed.

For the trial price define \(s=z+m\). The lower and upper \(s\) endpoints occur at opposite corners because \(m\) is decreasing and \(T+m(T)\) increasing. The function curve uses these two endpoints in each of three quadratic coefficients to bound the curvature by .035 in row one and .030 in row two. It uses the actual binary price. The function earlier uses the smallest displacement at this log odds and the largest center at the given radius. Convexity of the fee in the cumulative hazard justifies the node-dependent charge.

At each radius and offset use \(R_{ki}=1.02(\mathcal P(z_{ki},\ell+.50)-z_{ki})\). The computation checks this radius and the taper mean at both endpoint laws. The actual charge uses the convex combination of the auxiliary tapers at each common rank. Its mean therefore satisfies the same lower bound. For the variance of the conditional location mean use \(S_0'(Y_0+R_*)\) times the distance between adjacent radii as a bound on the difference.

## The binary supporting line and height

The supporting line for \(K(L)\le s\le8.80\), \(1.25\le L\le9.43\), uses the increasing second divided difference of the logarithm of the price ratio in Section 1 of Early.tex. The trapezoidal bound for \(1/t\) and the Jensen bound for \(x-\log(1+x)\) reduce the test at \(t=4.40\) to \(s=5.18,8.80\). The endpoint arithmetic at the start of check_levels is sufficient.

On \(1.25\le L\le8.53\) the same half-moment calculation as in the node prices gives a degree-sixteen lower polynomial for \(.984 f(K(L),L)\). All its Bernstein coefficients exceed .3446, including the uniform error.

## Corner integrals

For occupation use the auxiliary radius \(R=R_{ki}\) in the old price only. With \(D=\ell-\log\alpha\), \(s=\mathcal P(z_i,D)\), \(F=.986 f(s,D)\) and \(\lambda=-F\partial_s\log f(s,D)\), the intercept is
\[
 h_j=\alpha_j\left[F+\lambda(s-z_i-R)-p-
                       \frac{(\lambda-2aR)^2}{4a}\right].
\]
This equals the completed square in Early.tex. Check \(h_j<.092\alpha_j\). For the smaller mean include both possible intercepts \(h_0,h_1\) and take the lower bound for their minimum. The cap .092 permits one debit formula valid for both signs of the crossing expression. In the integral of the first entry use \(\mathbb E_T(R-v)_+^2=R^2-2Rm+\mathbb E_T v^2-J_2(R)\).

For spacing the function universal checks the ratio and derivative of the cosine bound at \(.55\) and the linear lower bound at \(.91\). This gives the same movement comparison on the full interval of slopes from zero through \(.427635\).

Put \(W_0=D_*-.055\), \(A_0=.984f(W_0,\ell)\), \(G=A_0(W_0/4-1/W_0)\) and \(A=A_0-G(W_i-W_0)\). In the debit alone decrease \(c_0\) by \((10^{-6}+\max(0,\overline c_0))\xi^2\), with \(\overline c_0\) its upper bound on the square at this offset. Verify that the resulting \(\widetilde c_0\) is negative. At the positive root \(\nu\), with \(b_2=a-B\), the debit has expectation
\[
 -\widetilde c_0-c_1m-b_2\mathbb E_Tv^2+
 b_2J_2(\nu)+(c_1+2b_2\nu)J_1(\nu).
\]
The debit estimates are used after applying concavity to the exact old prices. In the occupation formula the two terms containing the second positive-part moment at the taper radius cancel before evaluation.

## Recombination

At each of the twelve nodes the function support compresses all lower Bernstein coefficients in odds to a lower line. For an intercept minimum use both complete gains and take the smaller of their two lines at each end. Decrease the right ordinate to the smaller of the two ordinates. This is done before combining the mean endpoints. The function triple subtracts the mean variance charge and takes running minima of the three resulting quadratic coefficients. It preserves the order between the two odds ordinates. Thus the same \(D(u,v_y)\) is used throughout.

The function combine uses one adjacent pair at a time. The common location weights are \(1-u,u\). For multiplication by the bilinear odds chord, multiplying a degree-two polynomial in the center fraction by a line gives at index \(v\) the weights \((3-v)/3,v/3\) on the products with the line's left and right endpoints. The same rule for two lines gives the mixed coefficient as the average of the two cross products. In each of the three offset and four center coefficients, subtract the radius variance debit \(C M_s^2 d_r^2 u(1-u)/2\), where \(d_r\) is the distance between adjacent radii. The remaining expression is a quadratic in \(u\).

For Bernstein coefficients \(a,b,c\) of this quadratic take the smaller endpoint if \(b\ge a\) or \(b\ge c\). Otherwise verify both strict inequalities and take the value at the vertex, \((ac-b^2)/(a+c-2b)\). The whole calculation uses the same twelve nonlinear node prices for each comparison and row.

## Uniform polynomial enclosures

All arithmetic uses outward real balls with 208-bit working precision. The only polynomial variable in a gain is \(\xi\) on \([0,1]\). The separate height and supporting-line arguments are given above. Put \(\xi=(2+t+t^{-1})/4\) on the complex unit circle. Store a symmetric Laurent polynomial with exponents \(-n,\ldots,n\), \(n=16\), and an absolute uniform error \(e\). The sum of absolute coefficient bounds plus \(e\) bounds the norm. Products use full convolution, adding the absolute sum of discarded coefficients, both polynomial norms times the other error, and the product of errors once. All truncated candidates remain symmetric.

The basis \((t^k+t^{-k})/2=T_k(2\xi-1)\) has degree-\(n\) Bernstein coefficients
\[
 B_{jk}=\binom{n}{j}^{-1}\sum_{r=0}^{k}(-1)^{k-r}
       \binom{2k}{2r}\binom{n-k}{j-r}.
\]
This follows by taking the real part of \((\sqrt{\xi}+i\sqrt{1-\xi})^{2k}\) and multiplying by \((\xi+1-\xi)^{n-k}\). Convert by this fixed matrix and add \([-e,e]\) to every coefficient. The resulting upper and lower polynomials bound the actual function because the Bernstein basis is nonnegative and sums to one. The minimum lower and maximum upper coefficients enclose its range. None of the coefficients is treated as a sample value.

To invert a positive \(y\) with verified lower bound \(l>0\), form an arbitrary polynomial candidate \(z\) by six truncated Newton steps. The attached error is \(\|1-yz\|/l\). For a square root use seven reciprocal square-root steps followed by multiplication by \(y\). Verify a positive lower bound \(m_z\) for that candidate and attach \(\|y-z^2\|/(\sqrt l+m_z)\). All residuals use the full error rules. No convergence assumption is required.

Let \(d=16\). Expand the exponential and logarithm through degree \(d-1\) around the constant Laurent coefficient \(c\), using the norm \(r\) of the increment. Add respectively \(e^{c+r}r^d/d!\) and \((r/c)^d/[d(1-r/c)]\), checking \(0\le r/c<1\) in the logarithm. Polynomial evaluation uses Horner's rule with truncation debits at each multiplication.

## Gaussian moments

For a cut \(T\) let
\[
 R_j(y)=\int_0^\infty t^j e^{-(yt+t^2/2)/25}\,dt,\quad
 p_T(h)=e^{-(Th+h^2/2)/25}/R_0(T),\quad J_j(h)=p_T(h)R_j(T+h).
\]
Use \(R_0(y)=5Q(y/5)/\phi(y/5)\), \(R_1=25-yR_0\), \(R_2=25R_0-yR_1\). The unshifted moments are \(m=25/R_0(T)-T\) and \(25-Tm\). At a knot \(h=c+\delta\), \(J_1'=-J_0,\ J_1''=p_T,\ J_2'=-2J_1\). Expand \(p_T(c+\delta)\) through degree \(d-1\). For \(y=T+c>0\) the coefficients satisfy
\[
 a_{-1}=0,\quad a_0=p_T(c),\quad 25k a_k=-ya_{k-1}-a_{k-2}.
\]
The same recursion with both signs positive generates a coefficientwise majorant \(b_k\). The density error for \(|\delta|\le r\) is bounded by \(a_0 e^{(yr+r^2/2)/25}-\sum_{k<d}b_kr^k\). After integration multiply this bound by \(r^2/2\) for \(J_1\) and \(r^3/3\) for \(J_2\).

For binary separation \(s\) and log odds \(D\), split the harmonic integral at \(U=s(h-s/2)-D=0\) and set \(w=|U|/s\). Its signed moments \(V_j\), \(0\le j\le2\), use both half integrands
\[
 (\pm w)^j\frac{e^{-w^2/2-(s/2\pm D/s)w}}{1+e^{-sw}} .
\]
Then \(f=s^2\phi(s/2-D/s)V_0\) and \(M=D^2+(2DsV_1+s^2V_2)/V_0\). For \(u=e^{-sw}\) use the two bounds of the entry supplement, Proposition 1, with \(N=8\) and \(h=665857\). For each nonnegative half moment independently, the polynomial with denominator \(h+1\) gives a lower bound. Add \(2/(h-1)\) times the norm of the computed bound to its error before combining signs. At a scalar center use both denominators \(h+1,h-1\) to give the interval.

Expanding the polynomial in \(u\) reduces every integral to
\[
 I_j(y)=\int_0^\infty w^j e^{-yw-w^2/2}\,dw,\qquad j=0,1,2 .
\]
For a positive scalar \(c\) put \(q=(y-c)/(y+c)\) and \(J_j(q)=I_j(y)/(1-q)^{j+1}\). For \(Z\) standard Gaussian its characteristic function and integration in \(w\) give
\[
 J_j(q)=j!\,\mathbb E\left[(c-\mathrm i Z)^{-j-1}
 \left(1+q\frac{c+\mathrm i Z}{c-\mathrm i Z}\right)^{-j-1}\right].
\]
The exchange is absolutely integrable since \(y>0\). The ratio has modulus one. Hence the coefficient of \(q^k\) has modulus at most \((k+j)!/(k!c^{j+1})\). Use \(N=8\) terms and \(r\) the computed norm of \(q\), checking \(r(N+j+1)<N+1\). The error in \(J_j\) is at most
\[
 \frac{(N+j)!\,r^N}{N!c^{j+1}\big(1-r(N+j+1)/(N+1)\big)} .
\]
Multiply back by \((1-q)^{j+1}\) with this error included. The starting value is \(J_0(0)=Q(c)/\phi(c)\), with \(c\) the midpoint of the constant Laurent coefficient of \(y\). By Gaussian integration by parts and \(I_0'=-I_1\) the coefficients follow successively from
\[
 (1-q)^2J_1=1-c(1+q)J_0,\qquad
 (1-q)^2J_2=J_0-c(1+q)J_1,\qquad
 (1-q)J_0'=J_0-2cJ_1 .
\]
This evaluates the moving binary experiments without a separate mesh in displacement or log odds.

## Scope

The lower bounds exceed .00099 for occupation and .00401 under spacing failure. Keep the thresholds .00085 and .00400 in the statement. Apply both estimates separately at true cuts where the saving allowance is available. The physical implications on the two wings and for unused contacts still require the order in Inputs.md.
