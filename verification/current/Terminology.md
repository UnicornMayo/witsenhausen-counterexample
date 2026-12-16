# Witsenhausen manuscript terminology

Use these conventions for new statements, proofs, figures and handoffs. Introduce each local variable where it first occurs. If a calculation uses translated coordinates, specify the origin, the direction and the measure being translated.

## The control problem

| Symbol | Meaning |
| --- | --- |
| $X,x$ | Initial state and its realization. $P_X$ is its distribution, $G$ its distribution function, $\bar G$ its survival function and $\gamma$ its density when it exists. |
| $S,V,s$ | The first controller is the sender. Its deterministic policy is $S$. Its action is the controlled state $V=S(X)$, with realization $s$. The general problem also permits a conditional distribution of $V$ given $X$. The control input is $V-X$. |
| $Z,Y,y$ | Independent standard Gaussian noise, observation $Y=V+Z$ and observation value. Use $\phi,\Phi$ for the standard Gaussian density and distribution function. |
| $g,g(y),g_V$ | The second controller is the receiver. Its estimator is $g$, its estimate at $y$ is $g(y)$ and the fitted estimator is the minimum mean-square error estimator $g_V(y)=\mathbb E[V\mid Y=y]$. |
| $a,k,\sigma$ | The control-cost weight is $a=k^2$. Witsenhausen's original parameters are $k=1/5$ and $\sigma=5$, so $a=0.04$ and $X$ has variance $25$. |
| $J,J_*,A$ | Expected cost, global minimum and explicit feasible sender policy. The cost is the sum of the control cost $a\mathbb E[(V-X)^2]$ and the estimation cost $\mathbb E[(V-g(Y))^2]$. |
| $e_g(s), C(x,s), H(x)$ | Risk at an action, stage cost $a(x-s)^2+e_g(s)$ and its minimum over $s$. A minimizing action is a best response at $x$. Use “contact” only for the supporting-line interpretation in Section 3. |

## Branches, measures and the comparison

* Use **nondecreasing** for a sender policy unless strict increase is proved. A **switch** occurs at $t$ when the one-sided limits satisfy $S(t-)<S(t+)$. The jump size is $S(t+)-S(t-)$. A **branch** is a maximal interval of continuity within the state interval under study. Reserve **level** for a constant tail action.
* Use **restricted joint measure** for a restriction to a set of states with its original mass. Use **group** for a state interval together with its actions, and **ordered supports** when successive action supports are separated in the weak order. $\mu,\nu$ are action measures. $B$ is the overlap penalty. Use **control cost** or, for the Wasserstein representation, **transport cost**.
* A **risk center** $m$ minimizes the risk on a component of $\{e_g\le 0.34\}$. Its **site** $z$ is the test action. For a Type 1 site with $e_g(m)\le0.11$, use the inward shift parameter $\tau(z)$ and the observation weight $\rho$. For a Type 2 site with $0.11<e_g(m)\le0.34$, use $z=m$ and unit weight. Specify whether a spacing is between centers, sites or group means.
* $\xi_v$ is a risk bound. A dynamic-programming vertex records the site grid index and the label of a rounded risk bound. The site grid has step $1/20$. The state quadrature mesh has step $1/80$. Use **capped** and **uncapped** for the two gap rules. Keep $V^{\mathrm{fwd}}, V^{\mathrm{back}}$, $M$ and $J_{\mathrm{fail}}$ for the two Bellman functions, the adjusted path minimum and the minimum for failing paths.
* Use **local cost bound**, **pairwise overlap lower bound**, **error budget** and **rounding margin** for their respective quantities. Use **side**, **exterior half-line**, **inner group** and **outer group** for the geometry. Specify the orientation before using $z,z'$ for means, $x_{\mathrm{sw}}$ for a shared switch, $x_{\mathrm{end}}$ for a final switch and $L=\log(m_1/m_2)$ for a log mass ratio.
* In Appendix E use $dG(x)=\gamma(x)\,dx$ in the original coordinates. The centered action is $\widetilde V$, the linear predictor is $\widetilde v(x)$ and the quartic coefficient is $\beta_4$. The comparison constant $J_0=0.16691$ differs from $J_*$. Use **reference policy** and reserve **nominal** for the auxiliary cost and predictor. The Bellman potential splits a reference group cost between its two sides.

## Writing and code

Use dollar delimiters for inline math, `\varepsilon`, leading zeros in decimals, descriptive theorem titles and explicit reference labels. Preserve the spelling of cited titles. Keep established program names and literal verification output unchanged for replay. Explain any internal variable names in the surrounding text. Run checks/run.sh for the full verification. It runs Upper.py, Path.py and Appendix_E_guarantee.py. In Appendix F distinguish the kernel moments from the group masses used in Appendix E.
