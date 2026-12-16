# Auditing entry into the thirteen-group comparison

Start with [the ten-page proof](../Localization.pdf). The notation and references there apply to [the retained manuscript](../retained/main.pdf), Git revision `3479729acb33b5f08cab4e34f08cf5ed28d2542d`. Its supporting estimates are in a different PDF, [retained/Localization.pdf](../retained/Localization.pdf).

**Result of the review.** The initial occupation and joint reconstruction arguments connect on the original Gaussian law. The initial short-chain calculation supplies all seven bounds required for the extension. The later eleven-panel budget only enters the final extra comparison. With the analytic continuation and fixed-trial estimates in the retained proof, this yields the mass, action and phase conditions of the thirteen-group inequality. We found no localization defect that changes the stated endpoint. This is an audit of a computer-assisted mathematical proof. A numerical replay alone cannot prove the analytic hypotheses of the programs.

## Inference order

| Step | Where the argument is checked | Numerical evidence |
|---|---|---|
| Existence, full posterior, passing path | [Path](H63/path.md), [mask and tilt](H63/mask.md), [all-edge check](H63/ordering/ordering.md) | [288 tilt rectangles with both tails](H63/mask.txt), [406,010,880 edges](H63/ordering/ordered.txt) |
| From low risk to actual occupation | [H63 assessment](H63/STATUS.md), [proof](H63/H63.md), [initial groups](H63/initial.md), [outer groups](H63/outer.md), [true-cut trial](H63/trial.md) | [Initial](H63/initial.txt), [departures](H63/outer.txt), [height and recombination](H63/early_check.txt) |
| Initial geometry of one minimizing law | [Transfer into L63](H63/measure.md) | [Geometry, moments and log odds](H63/measure.txt) |
| Backward forces, site errors, rays and derivatives | [Kernel and physical identities](kernel/Kernel.md), [analytic estimates](kernel/Estimates.md) | [Exact active identities, 114 coarse rectangles, remote terms and four ray tests](kernel/Audit.log) |
| Starting geometry, short extension, source and action profiles | [Moment and trace argument](moments/Moments.md) | [Moment replay](moments/Proof.log), [seven bounds before extension](phase/BeforeBudget.log) |
| One common middle mass and displacement | [Second joint calculation](Joint.md), [phase argument](phase/Proof.md) | [192 bits](Joint192.log), [256 bits](Joint256.log), [archived wider enclosures](phase/PhaseReplay.log) |
| Nine-panel exclusion | [Short completion](phase/Completion.md), [replay guide](phase/README.md) | [Exact transfer](phase/Transfer.log), [chord](phase/Nine.log), [matrices](phase/Fixed.log) |
| Entry into the fifth and sixth branches | [E.3 and E.4](../retained/sections/geometry-details.tex), [supporting estimates §§3–4](../retained/Localization.tex) | [All three comparisons](../logs/Continue.py.log), [independent switch corners](../independent/checks/results/bridge.txt), [budget and endpoint tests](Transition.log) |
| Final restriction | [Original mass and common ranks](../retained/sections/value.tex), [trial estimates](../retained/verification/central/Gaussian.pdf) | [Retained checks](../logs/v13.log), [rank matrices](../independent/checks/results/rank.txt), [thirteen-panel chord](../independent/checks/results/phase13.txt) |

## Resolving the short-side dependency

On the first pass the right side has only three mean spacings. At this point, and only for this purpose, its first exterior fixed point exceeds 7.50. Use 22 coarse passes on the original eight measured groups for the whole closed middle-mean range [−.012,1.65]. The [ordinary replay](phase/BeforeBudget.log) gives the following outward bounds.

| Quantity | Obtained | Required by H63 |
|---|---:|---:|
| Middle mean | > .68882 | > .68 |
| Third mean | (21.0344,22.6753) | (21,22.68) |
| Last incoming switch | (17.5513,19.2318) | (17.55,19.24) |
| Last mean spacing | (6.9631,7.3374) | (6.96,7.34) |
| Switch minus inner mean | (3.47999,3.89388) | (3.47,3.90) |
| Outer mean minus switch | (3.25635,3.67025) | (3.25,3.68) |
| Last log mass ratio | (4.16287,4.99248) | (4.16,5) |

These facts allow the next physical attachment. On the resulting long right side keep the first mean upper bound **11.02**. Its spacing from the middle is at most 7.68. Do not substitute 7.68 for the mean. This eliminates an otherwise circular use of the long-wing geometry.

## Corrections and scope

* In H63 the active charged occupation estimate is .00085. The separate spacing test gives .00400. At optimality this first proves a conditional mass above .005 at risk below .17. The old .002 charge is unnecessary. A whole-component estimate above .609 follows only after attachment. See [the proof of the distinction](H63/H63.md).
* The active compact pressure calculation uses degree seven in the coarse stage and degree five in the signed stage. The older subdivision and power reversion are superseded. [Audit.py](kernel/Audit.py) supplies an exact algebra check of the active expressions in place of a reference to an unavailable Identity.py. The finite inclusion proof uses no convergence premise. A stronger conditional contraction with higher moments fixed is documented in [Moments.md](moments/Moments.md).
* A historical status line about an older weighted bracket is superseded by the four-cut test. The correct half-width for nine panels is .006. The signed short-side inequality is (1.65 − .006)² > 2.7. The [pre-budget replay](phase/BeforeBudget.py) disables the later conditioned comparison entirely.
* The provisional fifth endpoint is the minimum of the first departure, the fixed point plus 4.65 and the incoming switch plus 8.65. Use the full-width slope treatment in the archived localization §4. The action width is below .34 and the variance below .000817. The older narrower cap in the addendum cannot supply these inputs.
* The early-trial recombination uses the supplied interval ordinates. The contact-moment polynomials and full gain enclosures were reviewed and replayed. They were not all reimplemented. The second joint solver shares the physical kernel and moment routines. Some series and quadrature checks in the independent reports are diagnostics. The live analytic requirements include the local contact and posterior inequalities, remote interactions, trial interpolation and the receiver bounds for the fixed-trial comparison. Full formal verification remains open.

## Run

From the package root, use `python3.12 -B verify.py localization` for the extra checks. Run `python3.12 -B verify.py full` to include the original numerical proofs, continuation, both tail passes, and three exterior diagnostics. See the [root README](../README.md) for the additional independent calculations. The two historical manifests and all files in the retained tree are unchanged.
