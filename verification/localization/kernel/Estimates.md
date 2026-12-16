# Verification of the local analytic estimates

Use Kernel.md for the balance equations, the two ray alternatives and the remote counts. The formulas below use the active pair calculation in verification/methods/LowDegree.py, the local programs under verification/entry/L63/physical, and the five files patched in the temporary copy by verification/Phase.py using checks/shifted.py. The source formulas are in the L63 TeX sources, Compact.tex, Entry.tex §8, Localization.tex §2 and Supported.tex. This note gives the bridges between them. In particular the degree-ten and degree-seven signed truncations in the older Reconstruction are superseded.

## Binary overlap and pressure

Use local coordinates $x$ facing the neighbor at $d$, $w=d-x,\ u=1/d,\ X=x/d=1/2+v,\ Y=1-X$. For masses $M,N$ and $\ell=\log(M/N)$ set
\[
 \alpha=\frac{N\phi(w)}{M\phi(x)+N\phi(w)},\quad \beta=1-\alpha,\quad
 Z=\int M\phi(x)\alpha\,dx,\quad
 \langle R\rangle=Z^{-1}\int R M\phi(x)\alpha\,dx,\quad D=XY-u^2 .
\]
The unnormalized atom force and two increments are $d^3 Z\langle D\rangle,d^2 Z\langle Y\rangle/M,d^2 Z\langle X\rangle/N$. These follow by inserting the point draws in the kernels of Kernel.md. Direct differentiation of $f=d^2Z/N$ with masses $e^\ell,1$ gives $F=-f_d=d^3 Z\langle D\rangle/N$ and $f_\ell=f\langle Y\rangle$.

The law of $r=d^2v$ is proportional to $e^{-r^2/(2d^2)}/(2\cosh((r-\ell)/2))$. For $\ell\ge0$ the density of $|r|$ is proportional to $e^{-r^2/(2d^2)}\cosh(r/2)/(\cosh r+\cosh\ell)$, and its conditional sign mean is $\tanh(|r|/2)\tanh(\ell/2)$. Likelihood ratio order gives increasing signed moments in $d,\ell$. Reflect for negative $\ell$. The unnormalized integral $I_0$ increases in $d$ and decreases in $|\ell|$ by convolution of even decreasing functions. This proves the corner choices in integral.table and integrals. Only afterwards divide by the enclosing powers of $d$.

On $r=\ell\pm dy$, $y>0$, the half integrals use
\[
 P_j(z)=\int_0^\infty y^j e^{-zy-y^2/2}/(1+e^{-dy})\,dy,\qquad z=d/2\pm\ell/d.
\]
For $q=e^{-dy}$ the polynomial $(665857-T_8(1-2q))/(1+q)$ bounds the reciprocal after division by $665858$ below and $665856$ above. The Chebyshev identity $T_8(3)=665857$ gives divisibility. This gives the first three unsigned moments in Binary.half. For $r_j=P_j/P_{j-1}$, integration by parts gives $q_j=j/r_j-r_{j+1}=\mathbb E_j[z-d/(1+e^{dy})]$. Both $r_j,q_j$ increase by covariance, so
\[
 j/(z+b_{j+1})\le r_j\le b_j,\qquad
 b_j=(\sqrt{q_1^2+4j}-q_1)/2,\quad q_1=(P_0-P_2)/P_1.
\]
Apply this to the complement $P_j(z+d)=I_j(z)-P_j(z)$ with $I_j$ the integral without the reciprocal, $I_j=(j-1)I_{j-2}-zI_{j-1}$. Subtraction through order six gives Binary.power_half. The shift uses the original $z$ in $I_j$ and $z+d$ in the complement ratios. The active code needs no higher half integrals.

For the scalar corner tests put $R_j=\langle(dv)^j\rangle,\ D_*=d^2/4-1-R_2$. Differentiation at fixed $r-\ell$ gives
\[
 \partial_d R_j=(R_{j+2}-(j+R_2)R_j)/d,\quad
 \partial_\ell R_j=(jR_{j-1}-R_{j+1}+R_1R_j)/d .
\]
Thus $F=\phi(d/2)e^{\ell/2} I_0 D_*$ and the two point ratios to pressure, stripping the inner mass factor, are $(d/2\mp R_1)/D_*$. This also proves the log derivatives used in measurements.stats and two_boxes.point.

Here is a justification of the initial monotonicity region. Before Gaussian damping $r-\ell$ has transform $1/\cos(\pi t)$ by the beta integral. For $\ell\ge0$ comparison before and after damping gives $0\le R_1/d\le b=\ell/d^2$ and $R_2/d^2\le b^2+\pi^2/d^4$. Damping also lowers the second moment under the positive difference density of $r$ and $-r$ times $r$ on $r>0$, giving $0\le R_3\le R_1d^2(b^2+3\pi^2/d^4)$. For the lower mean bound tilt $r-\ell$ first by $-b$. Its mean is $-\pi\tan(\pi b)$, and the conditional signed mean at magnitude $t$ is $-t\tanh(bt)$, increased on average by the remaining even Gaussian damping. This gives the additional bound $R_1/d\ge b-\pi\tan(\pi b)/d^2$ in spacing26.corr.

On $d\ge4.91, |b|\le.176$ put $k=4.91^{-2}, V=.176^2+\pi^2 k^2,\ J=1/4-k-V$. Then $D_*\ge d^2 J>0$ and for $\ell\ge0$
\[
 -F_d/(dF)\ge1/4-[k/2+(1/4+k)V]/J>0,\quad
 1/2\ge F_\ell/F\ge1/2-.176(1/4+k)/J>0 .
\]
Reflect using $F(d,-\ell)=e^{-\ell}F(d,\ell)$. At entry $b\ge.175$ would give $d<6.98$ and $b<1/2$. Jensen gives $f\ge\sqrt{\pi/2}\,d\,e^{-d^2(.5-.175)^2/2-\pi^2/(2d^2)}$. The right side is log concave in $d$ and $.91 f/2>.211$ at both endpoints $4.91,6.98$, contradicting the outer site bound. The negative case follows from $\ell\ge-.554$. The signs in spacing26.fixed and squeeze therefore need only this strip. For a tested spacing the conditional source mean increases with either endpoint and at rate at most one under common translation by log concavity. Hence $u+d-\mathbb E[X\mid u+d/2+k<X<u+d+b']$ increases in $u,d$ and decreases in $k,b'$. This gives the directed corner tests.

## Compact corrections

Draw compact signals $U,d-V$ about their means. Put $A=1+a=\mathbb E e^{xU-U^2/2}$ and $B=1+f=\mathbb E e^{wV-V^2/2}$, using $f$ locally for the second tilt increment. Put $(b,c)=(u A',u^2 A'')$ and $(k,q)=(u B',u^2 B'')$ in their own arguments. With $\Delta=f-a,\ \rho=\beta a+\alpha f$, define
\[
 I=Xb-c,\quad J=Yk-q,\quad O=J+k,\qquad
 P=(u^2-Y(1+X))b+Yc,\quad Q=(u^2-X(1+Y))k+Xq .
\]
The common normalization removes $d^3 Z,d^2 Z/M,d^2 Z/N$. The force numerator is $DAB+PB+QA+2bk-ck-bq$ over $1+\rho$. The first site numerator is $YAB+IB-OA$ over $A(1+\rho)$. Reflect for the second. Indeed take the independent, unnormalized tilted moments of the two kernels
\[
 (1-U/d-V/d)[(X-U/d)(Y-V/d)-u^2],\qquad
 (1-V/d)(Y-V/d)-(U/d)(U/d-X).
\]
Subtracting the point terms gives $F_i+Q_i/(1+\rho)$, where
\[
\begin{aligned}
 F_T&=D(\alpha a+\beta f)+P+Q,&
 Q_T&=2bk-ck-bq+\Delta(\beta P-\alpha Q)-\alpha\beta D\Delta^2,\\
 F_L&=I-O+\beta Y\Delta,& Q_L&=I\Delta/A-\rho F_L,\\
 F_R&=J-b-I-\alpha X\Delta,& Q_R&=-J\Delta/B-\rho F_R.
\end{aligned}
\]
The last expression for $F_R$ uses $b+I=(1+X)b-c$. Integrate the corrections and divide by $\langle D\rangle,\langle Y\rangle,\langle X\rangle$ respectively before adding one. Audit.py checks these identities on the active AST.

For polynomials and the true tilts let $\mathcal A R=YR+u^2 R'$ and $\mathcal B R=XR-u^2R'$ with derivative in $v$. The log density derivative is $d^2(Y-\alpha)$ and $\alpha'=d^2\alpha\beta$. Thus in a mean replace $\alpha,\beta,\alpha\beta$ acting on $R$ by $\mathcal A,\mathcal B,\mathcal A\mathcal B/2$. In the linear force and left site this gives the two first-side terms
\[
 X(Y^2-u^2)a-Yb+Yc,\qquad -(XY+u^2)a+b-c
\]
and their reflections with signs $+,-$. The right site has the opposite linear mean.

Integration by parts on $v$ under any exponential tilt gives variance $\le d^{-2}$ by covariance with the decreasing logarithmic derivative of the remaining log-concave factor. It also gives, writing $M_j=\mathbb E|v|^j$ and $\mu=\mathbb E v$,
\[
 d^2 M_{2j}\le(2j-1)M_{2j-2}+d^2|\mu|\sqrt{M_{2j}M_{2j-2}} .
\]
Indeed apply covariance to $v^{2j-1}$ and the same score, whose mean is $d^2\mu$. Pairing gives $d^2|\mu|\le|\ell|$ before tilting. Under $e^{t x}$ or $e^{t w}$ add at most $d|t|$ by the variance bound. Thus $M_j\le M_6$ for $6\le j\le16$ coarse or $24$ signed, and $M_4,M_2\le1$ under $|t|\le2$ on the respective domains. These require $d^2>|\ell|+15$ or $|\ell|+23$, and $d^2>|\ell|+2d+3$. A pointwise convex combination of polynomials of degree at most twelve on the signed boxes has norm bounded by
\[
 B(P_1,\ldots,P_k)=\sum_i\max_j|[v^i]P_j|\,\sqrt{M_{\min(2i,6)}} .
\]

For $|U|\le h$, $\mathbb E|U|^p\le m_p$, truncate the likelihood in $U$ at degree $K$. The remainders of the likelihood and its first two observation derivatives, including weights $v^i$ for $0\le i\le2$, have norm at most
\[
 G=\frac{m_p h^{K+1-p}}{1-h}e^{m+1/2}\sqrt{\pi/(8m)}
\]
for $m\ge\langle x\rangle>0$. On the unit circle $\zeta=e^{i\theta}$ the tilted variance and moment bounds yield $\|v^i\zeta^j e^{\zeta x-\zeta^2/2}\|_2\le e^{\langle x\rangle\cos\theta+1/2}$. Cauchy's formula and $\sin s\ge2s/\pi$ on $[0,\pi/2]$ bound the angular mean by $e^{m+1/2}\sqrt{\pi/(8m)}$ since the mean increases with the argument. Sum the geometric tail. The normalized Hermite recurrence with $H_0=1,H_1=X$, $H_{j+1}=XH_j-ju^2H_{j-1}$ gives field coefficients $(H_j,ju^2 H_{j-1}, j(j-1)u^4 H_{j-2})$ times $d^j\mathbb E U^j/j!$. Use $(-d)^j$ on the second group's ordinary displacements.

For coarse entry take $(K,p)=(7,4)$. Compute the combined linear means before multiplying by uncertain moments. The polynomial norms use squares through degree sixteen. Bound $\|\Delta\|$ by the Euclidean norm of $\|a\|+V_B/2,\|f\|+V_A/2$ using the opposite variance caps. Indeed if $a\ge f$, then $0\le a-f\le a+V_B/2$ by Jensen, and conversely. Use the same argument for $v\Delta,Y\Delta,X\Delta$. For signed entry take $(K,p)=(5,6)$ and the individual radii. Jensen bounds all reciprocals by $C=e^{.005}$. Denote the two tail bounds by $g,h_1$. Field errors in norm are $(g,ug,u^2g)$ and their counterparts. Hence
\[
 e_\Delta=g+h_1,\quad e_\rho=\sqrt{g^2+h_1^2},\quad
 e_I=(1.5u+u^2)g,\quad e_O=(2.5u+u^2)h_1.
\]
The error of $\beta P-\alpha Q$ is bounded by $(3u+1.5u^2)e_\rho$ by expanding in $v$ and using convexity. For products use $[U,V]=\|\widehat U\|e_V+\|\widehat V\|e_U+e_Ue_V$ for the mean absolute error. In $Q_T$ charge the last term by $[\Delta,\Delta]/16+[v\Delta,v\Delta]/4$. For a numerator of mean absolute error $e$ use
\[
 \left|\left\langle\frac{Q}{1+\rho}\right\rangle-\frac{\langle\widehat Q\rangle}{1+r_0}\right|
 \le C\left(e+\|\widehat Q\|\frac{\|\widehat\rho-r_0\|+e_\rho}{1+r_0}\right)
\]
for any $r_0>-1$, by subtraction and Cauchy–Schwarz. Apply it first to $I\Delta/A$ and its reflection, then to the whole correction. For $F=\beta F_0+\alpha F_1$ use $\rho F=\beta a F_0+\alpha f F_1+\alpha\beta\Delta(F_0-F_1)$. This accounts for estimate and energy in LowDegree.py. Coarse entry instead applies $C$ directly and Cauchy–Schwarz to the full quadratic terms. Its numerator intervals contain zero, validating division by lower endpoints.

## Derivatives and normalization

At the tested mean first, let $p=\mathrm{He}_j(x)/(j-1)!$ and $t=ju\mathrm{He}_{j-1}(x)/(j-1)!$. Use $U_0=Yp-t$ and $L_0=p(I-O)+t(k+b)$. The compact neighbor increment in $e^{(j)}/(j-1)!$ is
\[
 W_0\left\langle U_0+
 \frac{L_0+\beta U_0\Delta+(pI+tb)\Delta/A}{1+\rho}\right\rangle,\qquad W_0=d^2 Z/M .
\]
This follows by multiplying the first site numerator by $p$ and subtracting $t(AB-bB-kA)$ for the posterior mean difference. Keep only $\widehat L_0+\beta U_0\widehat\Delta$ in the correction numerator. Its mean absolute error is bounded by
\[
 \|U_0\|e_\Delta+\|p\|(e_I+e_O)+\|t\|ue_\Delta
 +uh(\|pX\|+uh\|p\|+\|t\|)e_\Delta
 +C[\|p\widehat\Delta\|(\|\widehat I\|+e_I)+\|t\widehat\Delta\|(\|\widehat b\|+ug)] .
\]
For the omitted product change $\Delta$ first, using $|b|/A\le uh,\ |I|/A\le uh(|X|+uh)$, then apply Cauchy–Schwarz. Apply the reciprocal rule above once more. Here $h$ bounds the radius of the tested compact label.

The point pressure is $\Pi=H_i/\tau_i$, with the **full** multiplier including the ray. Hence $W_0=(m_{i+1}/M)\Pi/(d\langle D\rangle)$, with $m_{i+1}/M=e^{-\ell}$ if testing inside and one otherwise. Intersect with $d\phi(d/2)e^{-\ell/2}I_0$, using $\pi\exp(-(\pi^2+\ell^2)/(2d^2))\le I_0\le\pi$ by Jensen. Moving $d^j/(j-1)!$ into $W_0$ replaces $p,t$ by $H_j,ju^2 H_{j-1}$. The factor $d^{j+1}\exp(-d^2/8)$ decreases since $d^2>4(j+1)$. For the ray increment retain the original $W_0$. Reflect signed derivatives by $(-1)^j$.

## Unrestricted continuation on an adjacent pair

Write $A,B$ for inner and outer compact populations, $C$ for the ray of mass $rN$ at $d+\lambda,\ \lambda\ge s$, and $p=p_A+p_B$. At the outer site subtracting the change of its own fit as well gives the conditional difference
\[
 -\frac{p_Ap_C}{p+p_C}\left(\frac{Z_A-Z_B}{p}+\frac{Z_C-Z_B}{p_B+p_C}\right)
\]
for any conditional kernel averages $Z_j$. At the inner site the difference is $p_C(Z_C-Z_{A+B})/(p+p_C)$. The force gains an $A,C$ interaction and loses part of the $A,B$ interaction. Thus a common majorizing measure is
\[
 (p_A/p)\,\phi(w+\lambda)\,dx\,dC(d+\lambda).
\]
With $h=.364,\ V=.005,\ B_0=e^{V/2},\ X_*=|x|+h,\ Y_*=|w|+h,\ W_*=|w+\lambda|$, the three majorants for force and mass-weighted sites are
\[
 \begin{aligned}
 &(d+h+\lambda)(X_*W_*+1)+(d+2h)(X_*Y_*+1),\\
 &B_0[(d+\lambda)W_*+(d+h)Y_*+hX_*],\\
 &B_0[(d+h)X_*+2hY_*+\lambda W_*].
 \end{aligned}
\]
These follow directly from the two kernels using $m_i\phi_i/p_i\le B_0$ at a site.

For $s=0$ divide the observation factor by $Z/N$. Jensen bounds it by the point law tilted by $B_0\mathbb E_U e^{xU-U^2/2-w\lambda-\lambda^2/2}$. With $P=\langle X\rangle,\ Q=1-P$, the tilted mass is bounded by $B_0\exp(dPU-(dQ-U)\lambda)$ at fixed $U$. The mean of $x$ shifts from $dP$ by a number between $0$ and $U+\lambda$ in either order, by the variance bound. Average using $M(t)=1+V(e^{th}-1-th)/h^2\ge\mathbb E e^{tU}$ for $t\ge0$. For $d\in[l,b],\ell\in[0,E]$ put $u=1/l,\ t=h/l,\ c_0=1/2-Eu^2,\ y=\lambda/d$. This gives the factor
\[
 B_0 M(b/2+E/b)\exp[-(c_0 l^2-hl)y].
\]
The three root mean squares after division by $d$ are bounded by $f(P)+t+y,f(Q)+t+y,f(Q)+y$, where $f(v)=\sqrt{(v+t)^2+u^2}$. For force use Cauchy–Schwarz, AM–GM and convexity $f(P)+f(Q)\le f(c_0)+f(1-c_0)$. For the sites use $f(v)/v$ decreasing at the respective lower bounds $Q\ge c_0,\ P\ge1/2$.

For $s=4.60$ replace $p$ by $p_B$ in the denominator. At fixed $U$ use $\phi(x-U)\phi(w+\lambda)/\phi(w)=e^{-(d-U)\lambda}\phi(x-U-\lambda)$. Put $y=(\lambda-s)/d$. Relative to $Z/N$ the factor is at most
\[
 \frac{B_0 M(s)l}{\sqrt{\pi/2}}\exp\{-sl+E+(\pi/l)^2/2+(l/2-E/l)^2/2-(l-h)ly\}.
\]
Indeed use Jensen for $I_0$ and $e^{U\lambda}\le e^{Us+h(\lambda-s)}$. The remaining prefactor increases in $\ell$ and has log derivative in $d$ at most $1/l-s+b/4<0$. This proves the stronger decay $(l-h)l$ used by ray_rational.py in place of the printed $(s-h)l$. Now the three normalized rms bounds are $u\sqrt{(s+h)^2+1}+t+y,\ \sqrt{(1-(s-h)/b)^2+u^2}+t+y,\ \sqrt{(1+t)^2+u^2}$. The third uses exact cancellation of $\lambda$.

In each case divide by the point denominators using $\langle D\rangle\ge1/4-u^2-(E^2+\pi^2)u^4$ and the $P,Q$ bounds. The resulting polynomials have nonnegative coefficients. For $e^{-Gy}p(y)$ the rational verifier checks $(j+1)p_{j+1}\le Gp_j$ at every coefficient of its majorant, so evaluation at zero suffices. This proves the four triples in Kernel.md, independently of the number and locations of any later switches.

For derivatives use the $s=0$ change of density also when the ray has a gap. Let $m=b/2+E/b,\ G=l/2-E/l-h>0$. The factor including the site Jensen cost is at most $e^V M(m)e^{-G\lambda}$. Centering each tilted point law leaves a distribution dominated in convex order by $N(0,1)$. Indeed the density ratio to the Gaussian is log concave, so its excess over one is on an interval. Equal mass and mean force both crossings unless the laws agree. Subtract a secant of the convex function through them. Thus the same bound applies to the positive polynomials of the absolute centered coordinate below, replacing that coordinate by $|Z'|$ for $Z'$ standard Gaussian.

Write $P_j$ for the absolute-coefficient Hermite polynomial. Take $(a_*,b_*)=(m,2)$ on the inner side and $(b/2,1)$ on the outer. At $\lambda=s+y$ define
\[
 X'=a_*+h+\lambda+|Z'|,\qquad Y'=m+2h+\lambda+|Z'|,\qquad
 B_j(y)=b_*(b+3h+\lambda)\mathbb E[P_j(X')Y'+jP_{j-1}(X')].
\]
The tilted mean displacement proved above bounds the absolute test coordinate by $X'$ and all three absolute factors by $Y'$ before convex comparison. The two site majorants yield $B_j$ after adding the derivative's posterior mean term. Thus derivatives.ray_deriv charges
\[
 \frac{r W_0 e^V M(m)e^{-Gs}}{d^2(j-1)!}\max_k \frac{k!\,[y^k]B_j(y)}{G^k}.
\]
The maximum follows from the exponential series. Maximize the two alternatives separately for each derivative.

## Separate label and its ordered ray

For a compact centered draw $U$ with $|U|\le h$, variance $\le V$, write $A(x)=\mathbb E e^{xU-U^2/2}$ and $G=A'/A$. Independent copies give $\|G\|_{L^2(\phi)}\le Ve^{(V+h^2)/2}$ since $\mathbb E[UU'e^{UU'}]\le V^2e^{h^2}$. This gives $v_i<.000122$ off the terminals using the tabulated caps. For derivatives define
\[
 C_j(t)=\sum_{i=0}^j {j\choose i}^2 i!t^{2(j-i)},\quad
 a_j^2=e^{h^2}C_j(2h),\quad b_j^2=a_j^2+[C_j(2h)-2C_j(h)+j!]/h^2 .
\]
The derivative kernel gives, besides $2{\bf1}_{j=2}$, the Gaussian mean of
$[\mathrm{He}_j A''-(\mathrm{He}_{j+1}+2j\mathrm{He}_{j-1})A']/A$.
Replacing the denominator by one gives $-2j\,\mathbb E U^j$. The resulting absolute error before factorial division is at most
\[
 V^2e^{V/2}\sqrt{e^{h^2}/2}\,(a_j+b_{j+1}+2jb_{j-1}).
\]
Indeed $\|A-1\|_2^2=\mathbb E e^{UU'}-1\le V^2 e^{h^2}/2$. The squared norms of $\mathrm{He}_j A^{(k)}$ equal $\mathbb E[(UU')^ke^{UU'}C_j(U+U')]$ by Gaussian translation. For $k=2$ this gives $V^2a_j^2$. For $k=1$ take out $e^{UU'}-1$ first. In the remaining powers $(U+U')^{2l}$ centering removes both extreme terms, leaving at most $(2^{2l}-2)V^2 h^{2l-2}$ for $l\ge1$. This proves the $b_j$ bound and then derivatives.own_deriv by Cauchy–Schwarz.

For a ray with mass ratio $r$, normalized density $p_Q$, posterior mass $\eta$ and report $G_Q$, set $D=\eta(G_Q-G)\ge0,\ E=r e^{V/2}$. Since $\eta'=\eta(1-\eta)(G_Q-G)$ and $\eta/(1-\eta)\le E p_Q/\phi$, for $0<\theta<1$ one has
\[
 \int_I x^k D^2\phi\,dx\le
 \phi(0)E^{1-\theta}\frac{\pi\theta}{\sin(\pi\theta)}
 \sup_{x\in I,v\ge s}x^k(v+h)e^{-[\theta x^2+(1-\theta)(x-v)^2]/2}
\]
for $I=[0,\infty)$ or $k=0,I=\mathbb R$. Indeed $(G_Q-G)p_Q^{1-\theta}$ is bounded by $\sup_{v\ge s}(v+h)\phi(x-v)^{1-\theta}$ by concavity applied to $\phi^\theta$. The remaining integral in $\eta$ is at most $\int_0^1(\eta/(1-\eta))^\theta d\eta$. For the full integral take $x=(1-\theta)v$ and maximize $(v+h)e^{-\theta(1-\theta)v^2/2}$ on $[s,\infty)$. Add the compact norm before squaring. This proves the separate terminal price bound $v_n<.02460$, the tables in spacing26.population certified by ray_rational.py, and the refinement measurements.own.

For the positive half line bound the supremum by $P_{k+1}+(h+.607/\sqrt{1-\theta})P_k$ where $P_k=(k/(e\theta))^{k/2},P_0=1$, splitting $v=x+(v-x)$. On $x\le0$, $D\le E(h+.607)$. On $0\le x\le T$, $\phi(x)D\le E\phi(0)(x+h+.607)$ by Gaussian likelihood domination. Beyond $T$, $D\le 2x+h+.607E$, bounding the excess over $v=2x$ by $(v-2x)e^{xv-v^2/2}$. Integrate these bounds against each nonnegative monomial, using $T=\sqrt{2\log(2/E)}$. The exact derivative change before division is the Gaussian mean of $\mathrm{He}_j(D^2+2GD)-2j\mathrm{He}_{j-1}D$. Use coefficient signs on each half line and Cauchy–Schwarz for $2GD$ with $\|\mathrm{He}_jG\|_2\le e^{V/2}V b_j$. This is derivatives.ray_own, where both alternatives may be relaxed to the larger mass ratio and $s=0$.

## Terminal lower test and endpoint traces

For a real departure let $u$ be the terminal mean, $u+t$ the outward trace, $t>4.60$, and let $L\le\log(m_n/q(T))-V/2$. Up to observation $u+6.5$ the compact report is at most $u+h_0,\ h_0=.135$. Subtract the centered action in the tilted numerator and use Jensen, giving $Ve^{V/2}\max((e^{6.5h}-1)/h,6.5+h/2)<h_0$. At observation $u+t-y$ put $v=L+ty-t^2/2$ and $D=(t-h_0)/(1+e^{-v})$. On $v\ge b$ the checks
\[
 (t-h_0)(t/2+(b-L)/t)\ge1+e^{-b},\quad t/2+(L-b)/t\le6.5
\]
give $yD\ge1$. The compact likelihood is at least $q(T)e^v\phi(y)$. Earlier signals only improve the upper report bound, and every further offset $w\ge0$ satisfies $(D+w)e^{-yw-w^2/2}\le D$. Hence the full report is at most $u+t-D$.

Integrating $D^2$ gives the lower bound
\[
 H(t)=Z_b(t-h_0)^2\phi(t/2)e^{L/2-C_b/(2t^2)}/t.
\]
Indeed the remaining density in $v$ is $j(v)=e^{v/2}/(4\cosh^2(v/2))$ times $e^{-(v-L)^2/(2t^2)}$. The former has mass $\pi/2$, normalized transform $(1+2s)/\cos(\pi s)$, and mass $m_b=\arctan(e^{b/2})-e^{b/2}/(1+e^b)$ below $b$ by substitution. Use Jensen with $Z_b=\pi/2-m_b$ and $C_b=[(\pi/2)(L^2-4L+\pi^2)-m_b(L-b)^2]/Z_b$ since $b<L$.

With a price upper $p\ge e(u)+ct\delta$ the switch comparison gives $z\ge t/2+(H(t)-p)/(ct)$. For $t\le9.30$ this extra price margin follows from the remote bound against the $10^{-7}$ allowance or the $.21$ cap. For larger $t$, $t/2-.27/(ct)-\delta>4.19$. On the tested interval $k=-(\log H)'=t/4+1/t-2/(t-h_0)-C_b/t^3$ increases and is concave. Where $k>0$, $k^2-k'$ increases. Thus the checks $k(s)>0,\ k(s)^2>k'(s)$ and the left-end tangent test in crossing26.supported put $H$ above that tangent throughout the upper interval. Before $k$ becomes positive the difference from the tangent increases. AM–GM then gives the code's square-root lower. On the lower interval use the smaller endpoint by log concavity, testing movement at $4.60$ since under $z<4.19$ it increases. The artificial cap already has $z>4.209$. The five updates use increasing Gaussian hazard and do not require a later gap.

To see the uniform Taylor remainder directly, put $k(y)=(g(y)-y)^2+2g'(y)$ for the full report. For a label of mass $m>8\,10^{-9}$ and variance $V\le.01$, posterior relative entropy against the prior bounds $\mathbb E[(W-y)^2\mid y]$ by minus twice the log of the peak-normalized likelihood. Jensen on this label gives $0\le k(u+x)\le 2(x^2+K_0)$ with $K_0=V-2\log m<38$. Integration by parts gives $1+e(s)=\mathbb E k(s+Z')$. Thus $e''(u)\le2(3+K_0)$ and $K=c+e''(u)<100$. Moreover $(k(u+x)-x^2)^2\le 2K_0 k(u+x)+x^4$. Bessel's inequality for Gaussian Hermite polynomials implies $\sum_{j\ge3}e^{(j)}(u)^2/j!\le 2K_0(1+e(u))+3<100$. Gaussian translation of $k$ has an everywhere convergent series by the quadratic bound. Cauchy–Schwarz therefore bounds the remainder after degree five of $e'(u+y)$ by
\[
 10|y|^6\sqrt{\frac7{720}(1-8(.364)^2/49)^{-1}}<.998|y|^6\qquad(0<|y|\le.364).
\]
The branch inverse $s+e'(s)/c$ and slope bound $L$ give $K\ge c/L$.

For the trace step put $\mathcal D(y)=cy+e'(u+y)-e'(u)$, $K=\mathcal D'(0)$ and $B=\mathbb E[\mathcal D(S-u)/K]$. At signed contact distance $oh_*$ write $x=S-u=oh_*s$ and $A=c+oKB/h_*$. Stationarity gives $s=A/(\mathcal D(x)/x)$, with the polynomial quotient at zero. Integrating the cost derivative yields
\[
 G/h_*^2=A^2/(2K)-K(s-A/K)^2/2-s^2 x\sum_{j=2}^6 D_j x^{j-2}/(j+1),
\]
where $D_j=e^{(j+1)}(u)/j!$ for $j\le5$ and $|D_6|\le.998$ from the Gaussian remainder estimate. The integrated last coefficient is a weighted average within the same interval. It need not equal the coefficient at the trace. Multiplying by 25 and padding by $10^{-10}$ before intersecting the slope bounds gives precisely the shifted balance.trace update. The active derivatives.deriv call adds the separate compact derivative, its own ray change at an extreme label, both applicable neighboring increments including their ray changes, and the remote allowance. Its pressure input recovers only the binary scale.
