# Using the motion of the minimizing profiles to certify an interval

This is a refinement of the finite calculation in [Sections 4 and 7](../Stability.pdf). It is independent of the reported value bound. The usual interpolation error charges the full variation of a quadratic penalty across an interval. Part of that charge can be recovered from the change of the two computed policies. One can make this correction without solving for another profile.

Let $J_s(Y)=J(Y)+\omega\|q(Y)-s\|^2$, where $q$ is affine in the cuts, $\omega>0$, and $F(s)=\min_Y J_s(Y)$. Use the compact convex class and the first inequality of Theorem 4.1 with $Pf=\sqrt\omega\,\Delta q$. Choose fixed lower bounds $\mu_i\ge0$ on the group masses throughout the class. Compare **unscaled conditional profiles** by the distance

$$
d(Y,Y')^2=(z-z')^\top A(z-z')+\sum_i\mu_i |T_i-T'_i|_i^2 .
$$

This may be a pseudometric. All cut and group metrics must be common to the class. At each parameter $s_j$ let $\widehat Y_j$ be feasible, and let $g_j$ bound its linear minimization gap as in Section 7. Set

$$
L_j=J_{s_j}(\widehat Y_j)-g_j,\qquad
D_{ij}=d(\widehat Y_i,\widehat Y_j) .
$$

**Proposition.** For any convex weights $u_j$ and $s=\sum_j u_j s_j$,

$$
 F(s)\ \ge\ \sum_j u_j L_j
  -\sum_{i<j}u_i u_j\big(\omega\|s_i-s_j\|^2-D_{ij}^2\big).
$$

**Proof.** Apply Theorem 4.1 at the computed profile $\widehat Y_j$ with an arbitrary common competitor $Y$. The quadratic penalty cancels the possible negative term. The derivative of $J_{s_j}$ in the direction $Y-\widehat Y_j$ is at least $-g_j$ because the gap is certified over the whole class. The mass in the remainder is that of $Y$, so

$$
 J_{s_j}(Y)\ge L_j+d(\widehat Y_j,Y)^2 .
$$

Average the displayed lower bound in $j$ at one common $Y$. The left side equals $J_s(Y)+\omega\sum_{i<j}u_i u_j\|s_i-s_j\|^2$. On the right, the average squared distance dominates the sum of squared pairwise distances weighted by $u_i u_j$ over $i<j$, by the variance identity in the fixed cut and profile metrics. The average of the unscaled profiles need not be feasible for this identity. Minimize in $Y$.

**Scalar use.** For a cell $[a,b]$, put $K=\omega(b-a)^2-D_{ab}^2$. Minimize the quadratic $(1-u)L_a+u L_b-Ku(1-u)$ on $[0,1]$. If $K\le0$, use the smaller endpoint. Otherwise project $(K+L_a-L_b)/(2K)$ onto $[0,1]$. A lower bound exceeding the current feasible price discards the entire interval. Even if only the cuts are available, taking all $\mu_i=0$ gives a valid improvement. Use certified lower distances and upper gaps. This bound is never worse than the ordinary quadratic interpolation bound, so the same convergence argument applies.

The correction is exact for $J(y)=c y^2$ on a sufficiently large interval with $q(y)=y$, $c>0$, and exact endpoint solves. In this case $Y_s=\omega s/(c+\omega)$, $d^2=(c+\omega)|y-y'|^2$ and $F(s)=c\omega s^2/(c+\omega)$. The identity follows by substitution. No runtime gain is claimed for the Gaussian data.


**Retaining the actual mass dependence.** In a scalar cell set $\lambda=u(1-u)$, $\bar z=(1-u)\widehat z_a+u\widehat z_b$ and $r_i=|\widehat T_{a,i}-\widehat T_{b,i}|_i^2$. When $m_i(z)$ are affine and $A$ is positive definite, put $v=\sum_i r_i\nabla m_i$. The proof retains the competitor's mass and a cut square. Completing that square gives

$$
 (z-\bar z)^\top A(z-\bar z)+\lambda\sum_i m_i(z)r_i
 \ge \lambda\sum_i m_i(\bar z)r_i-\tfrac14\lambda^2 v^\top A^{-1}v.
$$

Thus in the price lower bound one may replace the contribution $\lambda\sum_i\mu_i r_i$ by the larger of that contribution and the right side above. The extra option is quartic in $u$. The quadratic rule alone suffices for convergence.
