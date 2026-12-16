# Independent check of the corrected thirteen-panel cost

The program `check_phase13.py` uses only the two JSON data files for the sender and its motion. Its argument is the root of the extracted certificate. It requires Python 3.12 and python-flint 0.9.0 with assertions enabled. All numerical tests use 208-bit real balls. The enclosure below assumes the correctness of Arb arithmetic.

## Quantity tested

For the trial in `retained/sections/value.tex`, lines 35–56, the program gives

\[
 \underline J_{13}(b)>
 .16692231009554064768247581466418+1.08459405554\,10^{-7} b^2,
 \quad |b|\le .000247 .
\]

Here the cost includes both subtractions in `retained/sections/certificates.tex`, lines 251–269. This verifies one input of the comparison. The scope excludes the existence and localization of an optimizer, the comparison between the optimizer and the trial, and the exterior estimates.

Write \(s=T_b(x)\), \(g\) for the report fitted to all thirteen panels, \(C=.04(s-x)^2+e_g(s)\) and \(F=.08(s-x)+e'_g(s)\). At each common endpoint \(q_j\) let \(W_j=\gamma(q_j)/(.04\Delta_j)\) for the upward jump \(\Delta_j\), with \(\gamma(x)=\phi(x/5)/5\). For each incident panel put
\[
 B_j(x)=C+.08\int_{q_j}^x(T_b(v)-v)\,dv.
\]
The calculation subtracts \(345\int F^2 dG\) and \(31.25\sum W_j(\mathbb E_j B_j-\mathbb E_{j+1}B_j)^2\) from \(\int C dG\). Only the means in the second subtraction use normalized panel masses.

The base action on the last panel uses the original coordinate restricted to 48.78. The velocity uses the new coordinate on the shortened panel. The opposite panel at phase \(b\) is the negative reflection at \(-b\). A direct binomial expansion evaluates the Legendre polynomials with primitive \((P_{k+1}-P_{k-1})/(2k+1)\) for \(k>0\). Both incident primitives are measured from the same physical cut. The program uses the eight phase nodes of Appendix F.3, a different source rule and observation grid, and a fixed real observation interval for the analytic extension.

## Analytic function for phase interpolation

Write \(b=.000247 z\). On and inside the Bernstein ellipse of ratio 500, \(|b|<.062\). Define the approximation by integrating the two risk expressions
\[
 (s-g)^2,\quad 2(s-g)+(y-s)(s-g)^2
\]
against \(\phi(y-s)\) on the fixed interval \([-65,65]\), using ordinary complex squares. The code checks coefficient bounds on each panel. For real panel coordinate \(u\in[-1,1]\) let \(c_i\) be the original moving constant coefficient even on the shortened panel. The affine source position satisfies \(|\Re X|<49\) and \(|\Im X|<.084\). The length \(L\) has real part and modulus between 6.5 and 8.6 and \(|\Im L|<.168\). The action satisfies \(|s|<45\), \(|\Im s|<.087\), \(|s-c_i|<.15\), \(|\Im(s-c_i)|<.0001241\). Consecutive real parts of centers differ by 6.35 to 8.9. These bounds follow from \(|P_k|\le1\), the absolute velocity sums, and the common length and cut tests at the beginning of the program.

The argument of the complex source factor \(L\gamma(X)\) is bounded in modulus by \(.168/6.5+.084(49)/25<.20\). Each panel mass retains more than .9 of its absolute integral. For real \(y\) between two consecutive real center positions, the arguments from the two incident panels, including the likelihood, have modulus at most \(.20+9.05(.087)<1\). Outside all centers, rotate by minus the phase of \(\phi(y-c_i)\) on the closest panel. Its angular bound is then \(.20+111(.0001241)+.15(.087)<1\).

At equal panel coordinate the log ratio of neighboring source moduli is bounded by
\[
 \log(8.6/6.5)+[8.6(98-8.6)+.084^2]/50<16
\]
because the real positions differ by a convex combination of the two real lengths. Moving one step away from an incident center on its side of \(y\), at real distance \(h\ge0\) from the starting center, the log ratio including likelihood is at most
\[
 16-\tfrac12\big[(h+6.35-.15)^2-(h+.15)^2-.087^2\big]<-3 .
\]
The bound applies at every subsequent step. All other panels together have absolute integral at most \(\epsilon=1/(e^3-1)\) times the incident absolute integral. Thus the denominator retains at least \((\cos 1-\epsilon)/(1+\epsilon)>.45\) of its absolute integral. In particular \(|g|<120\). The same argument works for positive quadrature weights shared across panels.

The truncated corrected cost is analytic on this ellipse since the integration domains are fixed in panel coordinates and all denominators are nonzero. It is even by reflection. The normal kernel has absolute integral below 1.01, also after multiplication by \(|y-s|\), using \(e^{.087^2/2}(\sqrt{2/\pi}+.087)<1\). Hence \(|C|,|F|,|B_j|<30000\) by \(|s-g|<166\), \(|s-X|<95\) and primitive length at most 8.6. Corrected mean differences have modulus below 80000. The total absolute mass is less than 11, and \(\Re\Delta_j>6\) implies \(|W_j|<1\). The modulus of the truncated corrected cost is below
\[
 11(30000+345\cdot30000^2)+31.25\cdot12\cdot80000^2 < 10^{13}.
\]
For real phase the omitted observations have \(|y-s|\ge20\), \(|s|,|g|\le45\). Each risk or derivative tail costs less than \(2[(90^2+180)\bar\Phi(19)+90^2\phi(19)]<10^{-73}\). The total difference between truncated and full corrected cost is below \(10^{-60}\) after taking squares and sums.

## Errors at a real phase node

Use Fejér's first rule of order \(n=112\) on each panel. Cosine orthogonality at \((j+1/2)\pi/n\) and the integrals of the Chebyshev modes give the weights in the code. They are positive and exact through degree \(n-1\). For modulus at most \(M\) on the ellipse of ratio 4, the error is at most \(M h\), \(h=8\cdot4^{-n}/(1-1/4)\). Indeed each Chebyshev coefficient has modulus at most \(2M4^{-k}\), and both the rule and the integral have norm two.

On this source ellipse, \(|u|\le17/8\), \(|\Im u|\le15/8\), and the affine restriction of the outer polynomial maps the ellipse into itself. The recurrence gives \(|P_k(u)|\le6^k\). The code checks the weighted sums for the nonconstant coefficients. Consequently \(|s|<47\), \(|\Im s|<2\), \(|X|<61\), \(|\Im X|<11\) and the Jacobian times density has modulus below 4.5. For any fixed estimator bounded by 45 on the real line, full risk and derivative have moduli at most \(92^2 e^2\) and \((184+3\cdot92^2)e^2\), respectively. Primitive length is below 25. Including the density and Jacobian, one can therefore use \(M=10^6\) for \(C,B_j\) and \(10^{13}\) for \(F^2\). Put \(D_1=13\cdot10^6 h\) and \(D_2=13\cdot10^{13} h\).

For the discrete source integrate over the mesh \(y=j/100\), \(-6500\le j<6500\). Set \(R=\widehat g^2-2s\widehat g\) with \(\widehat g\) the discrete fitted estimate. The formulas use the integrands \(R\phi(y-s)\) and \([(y-s)R-2\widehat g]\phi(y-s)\), adding \(s^2,2s\) exactly. The strip \(|\Im y|\le .18\) introduces the same Gaussian modulus factor on every panel. Rotate about the midpoint of the real incident centers, or the closest center on a ray. The phase angle is bounded by \(.18(8.9/2+.15)<1\). The preceding ratio argument bounds \(|\widehat g|<120\) throughout. Both strip boundary absolute integrals are below \(10^5\) by \(e^{.18^2/2}(240+1.18\cdot120\cdot210)<10^5\). Periodize on a step of .01 and shift each nonzero Fourier mode to a strip edge. Gaussian decay justifies the shift and the geometric sum of errors. The omitted real lattice tails are bounded by integrating the decreasing majorant from distance 19. Thus either error is at most
\[
 \omega=2\cdot10^5/(e^{2\pi(.18)100}-1)+10^{-72}.
\]

The discrete source and the original source have minimum costs within \(D_1\) by minimizing over the same bounded estimators. Hence using \(\widehat g\) on the original source incurs excess cost at most \(2D_1\), equal to the integrated squared report difference. For the force norm Cauchy–Schwarz with \(2+180|y-s|\) costs at most \(182\sqrt{2D_1}\). For the rank norm each incident mass satisfies \(W_j/m_i<36\) by integrating one unit into the panel from the cut, since \(e^{49/25}/.24<36\). Each panel occurs at most twice. Cauchy–Schwarz and the two incident means therefore cost at most \(2\sqrt{36}\cdot180\sqrt{2D_1}\).

With the report fixed at \(\widehat g\), source quadrature changes the force norm by at most \(\sqrt{D_2}\). For the rank norm, \(m_i>6\gamma(49)>10^{-22}\) implies \(\sqrt{W_j}/m_i<6\cdot10^{11}\). A discrete conditional mean of \(B_j\) has modulus less than \(10^4\) by the real action and state bounds. Subtract it before bounding the quadrature error for the numerator. The mass integrand is bounded by 5. Finally, total discrete mass is below two. Including observation error gives
\[
 D_F=182\sqrt{2D_1}+\sqrt{D_2}+2\omega,\quad
 D_R=2160\sqrt{2D_1}+2\sqrt{12}\,[6\cdot10^{11}(10^6+5\cdot10^4)h+\omega].
\]
The program bounds the computed norms by \(10^{-10},10^{-11}\), respectively. Propagating through the squares and adding \(D_1+2\omega+10^{-60}\) for raw cost and truncation gives the reported error \(d<5.4\cdot10^{-34}\) per node.

## Uniform interpolation

Form the degree-seven discrete cosine interpolant in \(t=2z^2-1\). The phase nodes in the program are the eight zeros of \(T_8(t)\). The sum of coefficient errors from the nodes is at most \(16d\). Evenness leaves only Chebyshev modes \(T_{2k}(z)=T_k(t)\) with coefficients bounded by \(2\cdot10^{13}500^{-2k}\). Each omitted mode aliases to zero or a signed retained mode, so the additional uniform debit is at most \(4\cdot10^{13}500^{-16}/(1-500^{-2})\). Add a further \(10^{-60}\) to return to the real full cost. The total debit is below \(2.631\cdot10^{-30}\).

The second derivative of the computed polynomial is bounded above by \(4c_2+\sum_{k=3}^7 k^2(k^2-1)|c_k|/3<0\), using the endpoint maxima of the Chebyshev derivatives. Thus its endpoint chord minus the uniform debit bounds the true corrected price from below on the full interval. The slope in \(b^2\) is twice the sum of the odd coefficients divided by \(.000247^2\). The intercept and slope in the first display round down from the ball enclosures in `phase13.txt`.
