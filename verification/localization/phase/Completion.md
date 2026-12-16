# Completing a short wing

This proof is for the original Gaussian source. All costs use the original mass. The only inputs from reconstruction are the .21 action bands, relative mass tolerance .032, last measured endpoint \(z-u_3>3.68\), and trial geometry verified by Transfer.py.

Write \(r_2,r,R\) for the final three right trial boundaries and \(C_3,c\) for the final two reference levels. Then \(26<r<28.2,\ r-r_2<7.6,\ 0<c-r<4.1,\ r-C_3<3.92,\ 7.61<c-C_3<8.16\). Put \(N=q(r)\) and \(t=\min(z,r)\), so \(r-t<.5\). Restrict the opposite wing, continue the minimizing inward trace at \(t\) to \(r\), and delete the ray beyond \(r\).

At the original estimator the square root of the cost divided by \(a\) is 1-Lipschitz in the state for any fixed action, and so is its minimum. Let \(B=\max(\sqrt{H(t)/a},r-t)\), \(v=x-t\). Thus continuation costs at most \(4aBv\) extra on \([t,r]\), while deletion saves at least \(a(B-v)_+^2\) per state beyond \(r\). Increasing hazard gives \(q(t)/N\le q(27.7)/q(28.2)<1.8\). Decreasing density gives \(u=N^{-1}\int_t^r v\,dG\le.25(q(t)/N-1)<.2\). Since \(w=\mathbb E[v\mid X>r]<.5+25/26<1.5\), Jensen's inequality bounds the increase by
\[
 aN[4Bu-(B-w)_+^2]\le4aNu(w+u)<.0544N.
\]

Refit on the prefix and add \(c\) on \((r,R)\). Given \(X>r\), the excess \(W=X-r\) has \(\mathbb EW^2<2\) by hazard above one, and \(r\mathbb EW=25-\mathbb EW^2\) by integration by parts. Since \(\mathbb EW>.8\), convexity in \(c-r\) bounds the added control cost by \(aN\max(2,4.1^2-2(4.1)(.8)+2)=.49N\).

With prefix density \(p=\sum p_i\), estimate \(g_p\) and new density \(p_c\), refitting adds exactly \(\int pp_c(c-g_p)^2/(p+p_c)\) to the estimation cost. For a block of mass \(M_i\) with \(h_i\le c-V\le D_i\), Jensen gives a contribution at most \(D_i^2\int\min(p_i,p_c)\). Splitting at \(c-s_i\) bounds it by \(D_i^2[M_iQ(h_i-s_i)+NQ(s_i)]\), where \(Q\) is standard Gaussian survival. For the preceding block use \((h_i,D_i,s_i)=(7.4,8.4,2.6)\) and \(M_i/N\le1.032q(20.6)/q(28.2)<e^8\) by increasing hazard. For all earlier groups use \((13,66,5)\) and \(M_i\le1\). The distances follow from the trial gaps in (6.5,8.2), the last gap above, and the bands. Since \(8\cdot10^{-9}<N<10^{-7}\), the overlap costs are below .50 and .002 times \(N\), respectively. The total increase is below \(1.0464N<1.05\cdot10^{-7}\).
