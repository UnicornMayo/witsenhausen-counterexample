# Main text, 25 numbered results and Algorithm 1

The final main-text root is `MainVerified`. The [original handoff](../baseline/MainHandoff.txt) applies to the unchanged baseline. See the [source comparison](../reports/SourceComparison.tsv) for the current edition. The numbered checklist below uses page references from the first manuscript. The [label index](../reports/Labels.tsv) gives the current locations at `8ed63d68f523ed7cdfa7362224b859e12181c777`. The signature checks are available under `reports/interfaces/Main*.txt`. References below to the original stage audits describe the checks that accompanied the input handoff.

## Ordered checklist

- [x] Theorem 4.9, `thm:mistakes`, comparison.tex p.20. Verified. General measurable X,V, ordered limiting actions, individual and shifted density estimates, both §6.5 applications for low-cost policies. MRegretBase defines all local quantities.
- [x] Theorem 2.1, `thm:neighbors`, populations.tex p.7. Sharp ordered-target decomposition with attainment and zero weights.
- [x] Lemma 4.2, `lem:project-binary`, comparison.tex p.15. Estimator-budget duality.
- [x] Lemma 4.3, `lem:adjacent-projections`, comparison.tex p.16. Adjacent projections.
- [x] Theorem 5.1, `thm:scalar`, reduction.tex p.21. Reduction to one variable.
- [x] Proposition 5.2, `prop:local`, reduction.tex p.22. Endpoint accounting.
- [x] Theorem 5.3, `thm:continuation`, reduction.tex p.23. Continuation and stopping.
- [x] Corollary 5.4, `cor:stop`, reduction.tex p.24. Affine bound.
- [x] Proposition 2.2, `prop:signed-kernel`, variations.tex p.8. All risk derivatives.
- [x] Theorem 3.2, `thm:carry`, switches.tex p.11. Transport and refitting.
- [x] Theorem 3.3, `thm:strict`, switches.tex p.13. Strict rank stability.
- [x] Corollary 3.4, `cor:switch-response`, switches.tex p.14. First-order contraction.
- [x] Proposition 3.1, `prop:rigidity`, switches.tex p.11. Rigidity with polynomial conclusion.
- [x] Theorem 4.1, `thm:gaussian-tests`, comparison.tex p.15. Convex closure.
- [x] Lemmas 4.4, 4.5 and 4.6 and Proposition 4.7. Exact masked minimum, interpolation, weight comparison, separation and translation.
- [x] Theorem 4.8 and Algorithm 1. Integrated the independent Bellman proof, finite tests and the general grid transfer.
- [x] Lemma 6.1, Proposition 6.2, Theorem 6.3, Corollary 6.4 and Theorems 6.5–6.6. Verified exact adjusted minima, localization, switches and branches.
- [x] Combined import and axiom audit for all dependencies. The lower bound remains 0.1669091.

## 4.9 and §6.5 — passed

Checked on f9db5a2bdeee62088a30ab51675d5f7f2acd4889. See proof-logs/Source49.txt, reports/interfaces/Main49.txt, proof-logs/Kernel49.txt and check49.sh. All 17 main modules, 212 declarations, 145 theorem declarations audited. Public theorem modules also passed leanchecker. Entry point MRegretResult.lean imports MRegretPolicy.lean and MRegretGeneral.lean.

MainPaper.Cross.mistakes gives the complete chain for arbitrary X,V on a probability space. The common estimator risk may be any measurable nonnegative function. A finite second moment of X, finite expected stage cost, nonzero positive cost parameter, minimizing action at each state and distinct switch positions with both limiting actions minimizing suffice. The bound only requires almost-everywhere upper bounds for the density and sum of translates. Bounds.min_jump specializes the summed estimate to the minimum jump. fraction_length proves the clipped fraction equals the normalized length of the intersection. The proof integrates a triangular test of area b², using b = m/(2D), instead of a rearrangement argument.

MainPaper.Cross.near_optimal and any_best_response cover arbitrary joint action laws with Gaussian first marginal and measurable initial receiver of cost ≤ U₀. Minimizes U k, with U and k measurable, identifies J_* separately. The low-cost joint law need not minimize. The new modules derive the exact joint refit identity, three or four central switches, 5.34 and 5.67 jump bounds and >5 separation, and <0.00321 and <0.00500 bounds with the refitting term retained. The 0.1669091 bound is imported via AppendixABCDE.minimizer_lower. The conditional use of the separate classical attainment result is the agreed scope.

## 2.1 and its group application — passed

Checked on 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. The source populations.tex and the 4.9 and §6.5 targets match the original. The Bellman section changed and needs reconciliation at assembly. See proof-logs/Source21.txt and proof-logs/BellmanRevision.diff. The audit covered 10 new modules, 119 declarations including 101 theorem declarations. Both public modules passed leanchecker. See reports/interfaces/Main21.txt, proof-logs/Kernel21.txt and check21.sh.

MOrderedMain.lean gives MainPaper.Ordered.neighbors, minimum, form_deficit and adjacent for the first n sites of arbitrary sequences indexed from zero. The interval notation for R uses the half-open interval [i,j). Γ includes both endpoints. Zero weights are permitted throughout. The sharpness statement only changes targets strictly between the two endpoints. MOrderedGroups.lean gives integrated, increment_nonneg and adjacent_lower for finite nonzero action measures with finite second moments and ordered supports. ordered_supports_iff connects pointwise support ordering to the extended supremum and infimum in print. The exact decomposition splits the pooled excess risk into adjacent pairs and all remaining integrated increments.

## 4.2 and the two-target formula — passed

Compared the entire passage from the setup of the finite estimation problem through the two-target formula against 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. It is unchanged. See proof-logs/Source42.txt, reports/interfaces/Main42.txt, proof-logs/Kernel42.txt and check42.sh. All 13 modules and 96 declarations audited, including 71 theorem declarations. The three public modules passed leanchecker.

MainPaper.Budget.project_binary in MBudgetResult.lean uses arbitrary finite index types, nonnegative integrable weights, observation-dependent targets in L² of the sum of the weights, and nonnegative finite budgets. It uses extended nonnegative risk integrals, so infinite costs cannot qualify through the convention for nonintegrable real-valued integrals. Data.feasible_iff supplies the bridge. Data.minimum and Data.price_min identify the pointwise and integrated minima. Data.budgets in MBudgetMain.lean derives sufficiency through weak compactness in a real Hilbert space, convexity, and finite-dimensional separation. Binary.harmonic_min and Binary.error_budget in MBudgetBinary.lean give the explicit two-target formula and attained minimum equal to the dual supremum, including r = 0. No lower bound on the observation weights is imposed.

## 4.3 — passed

Checked against 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. No change to the statement or proof. See proof-logs/Source43.txt, reports/interfaces/Main43.txt, proof-logs/Kernel43.txt and check43.sh. The audit covered all 15 modules in this import closure and 114 declarations including 84 theorem declarations. Both public modules also passed a direct call to the LeanChecker replayFromImports routine, the same routine used by the standard command.

MainPaper.Budget.Data.interior and Data.endpoints in MProjectionRisk.lean give the two local risk estimates for the actual interval projection, including equality of neighboring targets. MProjectionMain.lean proves adjacent_projections for n+1 pointwise ordered targets with n adjacent pairs, a common square-integrable estimator and arbitrary nonnegative weights. This includes the single-target case n = 0. Data.pair_le uses the two-target weighted price from 4.2, and count_pairs combines the local inequalities exactly once at each index.

## 5.1 — passed

The reduction and the preceding setup match 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. See proof-logs/Source51.txt, reports/interfaces/Main51.txt, proof-logs/Kernel51.txt and check51.sh. The audit covered 20 modules with 270 declarations including 185 theorem declarations. LeanChecker.replayFromImports is invoked directly for the three public modules.

MainPaper.Scalar.compare in MScalarAbstract.lean proves the estimate in any real inner-product space. MScalarSpace.lean realizes the inner product and norm on the unit interval by multiplying each coordinate by the square root of its mass under the second layout. The rank is uniform under any nonatomic conditional law. MScalarResult.lean proves partition_policy for disjoint positive-mass groups, using normalized state restrictions, and recovers the cost with a receiver fitted on their union. MScalarPolicy.lean derives the proxy bound from Theorem 2.1, and MScalarMain.lean proves zero_allowance for restriction with refitting.

MainPaper.Scalar.scalar, with Params.Valid and Estimates, assumes attainment, the two policy comparisons per minimizer with a common statistic, ordered action supports of the second policy, the fitted cost bound, the reference bound and the stated gradient estimates. State and action second moments are those in the model. There is no new existence or differentiability premise. The infimum is taken in the extended reals to include unbounded-below families. scalar_witness also gives a particular statistic satisfying the lower bound and the usual real-valued infimum when finite.

## 5.2 — passed

The statement and setup agree with 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. See proof-logs/Source52.txt, reports/interfaces/Main52.txt, proof-logs/Kernel52.txt and check52.sh. Audited 14 modules and 193 declarations including 98 theorem declarations. The four public modules passed LeanChecker.

MainPaper.Local.local_identity in MLocalIdentity.lean proves the exact signed integral identity for a group under a symmetric nonatomic state law. Scheme.ℓ is defined by reflection of the right reference endpoint. The correction functions are evaluated after the choice of neighbor, mass ratio and breakpoint values. Partition.ofCorrections makes the reflected and absent neighbors explicit. The accounting works with arbitrary supplied corrections and does not require a bound on the transfer beyond its reflection identity. Partition.total groups the two contributions per interior switch and retains both exterior terms, the original tail probabilities and every error allowance. The assumption on the retained cost is Partition.Bounds.cost, as in print.

MLocalMain.lean proves local_total and fitted_local, including one group. MLocalResult.lean proves local_comparison for any common receiver with finite error. MLocalReceiver.lean supplies the variance decomposition and the comparison with refitting on the retained interval. The control and action moments are those of the model.

## 5.3 — passed

The setup, statement, proof and subsequent stopping observations match 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. See proof-logs/Source53.txt, reports/interfaces/Main53.txt, proof-logs/Kernel53.txt and check53.sh. The 37 modules in this import closure contain 334 declarations including 262 theorem declarations. LeanChecker replayed five public modules.

MainPaper.Continue.end_min in MContinueDual.lean proves attainment and the exact positive-weight supremum for a terminal measure with finite second moment. end_min_extended includes every measurable estimator, even one with infinite risk. The omitted zero weight does not change the supremum. A negative upper bound would force a nonnegative penalty to be at most −1 by one explicit choice of multiplier.

Terminal is an arbitrary nonzero submeasure with the required support order, including the entire retained action measure. MContinueOrder.lean proves posterior and penalty order. MContinuePoint.lean proves the exact tail projection inequalities and the resulting lower bound at every higher action, with potentially infinite risk included. MContinueMain.lean gives continuation for fixed measurable sender and receiver of finite cost. It uses the stated support order and an almost-everywhere lower bound on risk only at the actual action. The inner infimum uses all upper bounds of the retained support. The offered risk bound is extended real, allowing positive infinity to exclude an action. The integrals of nonnegative quantities and both infima use extended nonnegative reals. offer_eq proves agreement with the printed expression. MContinueResult.lean proves the exact one-sided and two-sided cost identities and the strict exclusion test.

## 5.4 — passed

Compared against 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. No changes to either alternative or the weight constraints. The 41 modules in the closure contain 377 declarations including 295 theorem declarations. See proof-logs/Source54.txt, reports/interfaces/Main54.txt, proof-logs/Kernel54.txt and check54.sh. Three public modules passed LeanChecker.

MainPaper.Stop.on_tail constructs Setup directly from the support, moment, finite-cost and weight hypotheses using the original restricted measures. Setup.tail_price uses the projection theorem from 5.3. MStopMain.lean proves stop, stop_only and quadratic_case. The measurable lower function need not have an integrable negative part. MStopSigned.lean therefore uses the nonnegative and negative parts to form the signed extended integral. The dominating function is integrable, ruling out an infinite positive part. stop_real and stop_only_real give the ordinary integral versions, the latter using only the first state moment.

## 2.2 — passed

The signed-kernel passage in variations.tex is unchanged at 08e9d148f5c0c1ce7a46adf27933488b3a2207f7. See proof-logs/Source22.txt, reports/interfaces/Main22.txt, proof-logs/Kernel22.txt and check22.sh. The audited closure contains 10 modules and 70 declarations including 54 theorem declarations. Four public modules passed LeanChecker.

MainPaper.Kernel.posterior_derivatives and signed_kernel in MKernelMain.lean hold for every integer order j ≥ 0 and every real action. The proof works for an arbitrary nonzero finite action measure, even without its second moment. MKernelHermite.lean relates Appendix E’s Hermite polynomials to the precise derivative quotient and uses Appendix F orthogonality to obtain the correction 2 at j = 2. MKernelZero.lean uses Appendix D integration by parts. MKernelConvolution.lean controls the derivatives of the Gaussian convolutions on neighborhoods of each action by a constant times 1/(1+y²). MKernelPosterior.lean identifies the normalized posterior integral, proves integrability and gives the full observation-density weighting law post_add after adding any nonzero finite group.

## 3.2 — passed

The target and its setup in switches.tex match the initial source through 7e4951aed42e73650c2407f11092db0180180612 and 33363ed2b3530c1c9026f7ca2f9049194b1affc9. The intervening revisions changed the introduction and appendix files, including a clarification of boundedness from below for Lemma A.1 in sites.tex. The Bellman comparison and Algorithm 1 are now handled separately by the manuscript team. See proof-logs/Source32.txt, reports/interfaces/Main32.txt, proof-logs/Kernel32.txt and check32.sh. The audited closure contains 32 modules and 443 declarations including 343 theorem declarations. Five public modules passed LeanChecker.

MainPaper.Carry.density_carry in MCarryResult.lean uses a continuous positive density, positive control coefficient, state and action second moments and a right-continuous best response to the fitted receiver. The rank displacement is extended by zero, C¹ with support contained in the open interval. Only positivity of 1 + f′ on the interval is assumed. The policy is proved nondecreasing. The quantile, rank change, moved policy, changed measure and its finite moment are all constructed. Quantile.switch_motion identifies the one-sided limits and the change in probability to the left. Shift.ofPieces also admits piecewise linear changes.

The Stieltjes measure is constructed by pushing forward Lebesgue measure on action levels through the inverse rank and restricting to the open interval. The exact chain identity follows from the minimizing-action inequalities by subdivision in the values of Q. Integrating the region between the rank graphs in the two possible orders proves RankPolicy.transport without any global bounded-variation hypothesis. The half-open intervals account for the jump atoms. Uchange_signed, refitting and covariance_saving identify the residual and the fitted saving with those of the paper.

## 3.3 — passed

The setup, statement and proof match 33363ed2b3530c1c9026f7ca2f9049194b1affc9. See proof-logs/Source33.txt, reports/interfaces/Main33.txt, proof-logs/Kernel33.txt and check33.sh. The audit covered 58 modules with 642 declarations including 513 theorem declarations. Seven public modules passed LeanChecker.

MainPaper.Strict.strict in MStrictResult.lean uses the standing hypotheses just before Theorem 3.2 and optimality among measurable senders with finite second moment. It constructs one continuous linear extension of the observation residual, proves the norm bound globally and obtains both strict stability and finite cost growth after refitting on every compact rank set. Regular.quadratic gives a quantitative remainder for both signs of the perturbation. Regular.extended_parts and Regular.on_spike extend the inverse-rank formula to measurable square-integrable representatives, including single switches.

The argument in MStrictGap.lean uses compactness of the kernel derivative image. Analyticity and strict ordering put each kernel derivative in the closure of images of disjointly supported tests. A uniform bound on the norm of approximating tests then yields a strict gap by testing the contraction on both signs of the perturbation. This avoids a separate theorem about attainment of the operator norm. The finite growth constant is (1−ρ)²/(2(1+ρ)). There are no independent compactness, regularity of the inverse rank, or spectral assumptions.

The separate Bellman team reports completion of Theorem 4.8 and Algorithm 1 on 33363ed. This independent proof is outside the fourteen-item queue.

## 3.4 — passed

The source was checked on 33363ed and again at dece0e494561cb4b831ed720deb967c26662e41f. The switch section is identical. Revision 8749762 clarified positivity, centering and initial-interval hypotheses in Appendix E. Revision dece0e4 changed Appendix C and introductory material. See proof-logs/Source34.txt, reports/interfaces/Main34.txt, proof-logs/Kernel34.txt and check34.sh. The audit covered 81 modules with 831 declarations including 673 theorem declarations. Eight public modules passed LeanChecker.

MainPaper.Response.switch_response in MResponseResult.lean considers an arbitrary finite set of distinct switches with exactly the two limiting minimizing actions, under the same density, best-response and global optimality hypotheses as Theorem 3.3. The shift assignment is explicit and preserves the original action at the two endpoints of each open reassignment interval. The endpoint convention does not affect the law. assignment_exact and assignment_law verify the actual policy and its distribution. variation gives the derivative for simultaneously moving actions and the expansion uniform on compact action sets.

Crossings requires existence of a best response, one rank for each crossing shared by every best response throughout a common neighborhood, and the vector derivative at zero. The proof compares the old minimizing actions at two perturbed states bracketing the new threshold. The matrix argument uses Appendix F's Mix.kernel_iff and the spike formula of Theorem 3.3. Contraction asserts both strict matrix inequalities, that the entire complex spectrum is real and contained in (0,1), and the common weighted norm contraction including differences of vectors.

## 3.1 — passed

The source and its stationarity setup are identical at dece0e494561cb4b831ed720deb967c26662e41f. See proof-logs/Source31.txt, reports/interfaces/Main31.txt, proof-logs/Kernel31.txt and check31.sh. The audit covered 41 modules with 506 declarations including 383 theorem declarations. Eight public modules passed LeanChecker.

The eight MRigid modules from the manuscript team were built here and checked against the source. MRigidResult.lean packages MainPaper.Rigid.rigidity and links the best-response hypothesis used in Theorems 3.2 and 3.3 to stationarity. The proof works for arbitrary stationary probability laws with a common positive control coefficient, finite action second moment and diffuse state marginals. It identifies the laws from a common nonzero submeasure. On a common diffuse state law, stationary measurable policies agreeing with positive probability agree almost surely. Agreement with a polynomial forces its degree to be one and identifies the sender with it almost surely. Entire extension, the inverse relation, the mean and threshold identities and the polynomial argument are proved internally. No density or prior analytic regularity is required of the state law.

## 4.1 — passed

The source from the definition of a weighted test through the quadratic majorant is identical at dece0e494561cb4b831ed720deb967c26662e41f. See proof-logs/Source41.txt, reports/interfaces/Main41.txt, proof-logs/Kernel41.txt and check41.sh. All twelve MTest modules supplied by the Gaussian tests team were rebuilt here. LeanChecker replayed all twelve. The combined main-text import audit covered 14 modules and 222 declarations including 164 theorem declarations. The independent 27-module audit, including earlier dependencies, covered 347 theorem declarations. The original independent logs are retained under proof-logs/independent-41.

MainPaper.Gaussian.gaussian_tests in MTestMain.lean proves convexity of the closure, the integrable quadratic expansion, the extended infimum and membership exactly when all real supporting inequalities hold. Test.derivatives allows every nonnegative integer order and every fixed measurable observation weight in [0,1]. The singular cases of the quotient, the possibility of divergent savings and the negative-curvature case are included. closure_needed gives the unattained pair in the closure. major gives the polynomial comparison pointwise and majorant_bound integrates it under the integrability needed for a real integral. The convexity argument uses subdivisions of simple-function level sets by conditional ranks.


## Combined comparison and applications

The namespace is `MainPaper` unless another namespace is given. `reports/interfaces/MainSupport.txt` records the full types and definitions for 4.4–4.7 and 6.5–6.6. `reports/interfaces/MainBench.txt` does the same for 6.1–6.4 and the cost conclusions. Together with the audit for 4.8 these cover the eleven additional numbered results.

| Label | Lean entry point | What the statement covers |
| --- | --- | --- |
| 4.4, `lem:binary-comparison` | `TwoActions.minimum_extended`, `unmasked`, `binary_comparison` | Attainment for two masked actions, including measurable competitors of infinite risk. Joint concavity in squared distance and log odds, with both equality boundaries and strict increase in squared distance. |
| 4.5, `lem:weight-change` | `TwoActions.weight_change`, `convolution`, `AppendixB.Weight.gaussian_eq` | Pair cost comparison, the positive even function case with integrability at the given shift, and equality for the Gaussian. |
| 4.6, `lem:separation-test` | `Separation.second`, `comparison`, `Criteria.separation_test` | Every λ greater than 1, the differential comparison for positive λ and the full interval criterion. The additional minima and component results are included. |
| 4.7, `prop:translation` | `Translation.risk_translation`, `pooled_band`, `weighted_bound` | Both signs of the displacement with its square at most 1/2. No stationary point premise. Includes the measurable observation weight. |
| 4.8, `thm:path` and `alg:ordered-path` | `Bellman.theorem_4_8`, `Bellman.Graph.algorithm_one`, `finite_test`, `Bellman.selected_survives` | General Bellman comparison, finite witnesses including equality, selected pairs and a nonattainment example. |
| 6.1, `lem:gaussian-separation` | `Benchmark.separation` | Strict convexity at the threshold 46/135, component diameters and separation. |
| 6.2, `prop:two-minima` | `Benchmark.exact_minima`, `rounded`, `two_minima` | The attained adjusted minima are 0.1665333834297198835 and 0.1670340399629289185. Includes admissibility on every draw, the average comparison, a realization for each ordered family and the empty case. |
| 6.3, `thm:path-localization` | `Benchmark.path_localization` | Any joint law with the prescribed state marginal and fitted cost below the failure threshold. |
| 6.4, `cor:middle-centers` | `Benchmark.middle_centers` | Exact alternatives for the central list, with both neighbors for every nearest risk center including ties. |
| 6.5, `thm:single-switch` | `Branches.single_switch` | The actual discontinuity set for every best response, two and only two minimizing actions at the switch, all displacement and risk bounds. |
| 6.6, `thm:central-branches` | `Branches.central_branches`, `arbitrary_receiver`, `joint_optimal_version` | Four or five analytic branches, 0 < S′ < 0.266 up to the one-sided limits, all jumps above 5.03, and both jumps flanking a nearest center above 5.43. |

The 6.6 hypotheses about low cost describe the fitted estimator and every best response to it. They do not identify a general low-cost sender with a best response. For an optimal joint law, a feasible comparison strictly below the failure threshold gives a nondecreasing sender version. `Branches.graph_of_cost` proves that the controlled state agrees almost surely with this sender evaluated at the initial state. `Branches.receiver_of_graph` identifies the fitted estimators pointwise. For a deterministic optimum, `arbitrary_receiver` allows an arbitrary original measurable receiver.

The support checks include the local minimum application of 4.1 and the one-test calculation between 4.4 and 4.5. The binary proof reuses sixteen earlier independent audit modules under new module paths. The separate Bellman contribution comprises twenty modules and an integration root. Its verification appears in `reports/interfaces/Main48.txt` and `Kernel48.txt`.

## Revised appendix interfaces

The general grid transfer in `VerifiedGridBellman` includes `GridTransfer.Exterior.zero_prefix_forward` for growing prefixes, `GridTransfer.rounding_margin_exact` for exact nodal margins and `GridTransfer.BellmanLink.spacing_from_sweeps` for the passage from Algorithm 1 to spacing. The last theorem assumes that each draw realizes the specified path, selected edge, spacing and raw cost. Those are the data needed to apply the abstract rule. The numerical benchmark uses the independent checked graph proof `Grid.certified_graph` and the proved realization in `Benchmark.two_minima`. It requires no supplied numerical graph certificate or new realization assumption. See `reports/interfaces/MainGrid.txt`.

The amendments in `MBridgeAmendments` include the lower-boundedness condition at A.1, positivity of D and centering at b(z) in E.5, and the initial interval version of E.6. The latter uses reference switches in the box, nonnegative bounds on positive-length initial intervals and allows a zero bound when the switch does not move. Separate Hermite truncations and `MainPaper.Rigid.entire_risk` for nonzero finite measures are also included. See `reports/interfaces/MainAmend.txt`. These are targeted extensions of the archived A–F release.

## Source reconciliation

The four sections populations, variations, switches and reduction agree byte for byte with the first target. The complete comparison and benchmark sections agree with 33363ed, including the revised Theorem 4.8 and Algorithm 1. `proof-logs/SourceAll.txt` records the hashes. The A.1 correction at 33363ed and the E.5 and E.6 corrections at 8749762 are included above. Revision dece0e4 updated Appendix C. The comparison for 8ed63d6 is recorded in `proof-logs/Notation.diff`. The latest edits adjust notation, typography and explanations, including side-specific coefficients, a renamed spacing surplus and the explicit factor 0.01. They preserve the hypotheses and constants used here. Changes to the supplementary program's printed labels do not enter the Lean proofs.
