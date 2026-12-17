# Numbered comparison and benchmark results

Checked against `sections/comparison.tex` and `sections/benchmark.tex` at Overleaf main `8ed63d68f523ed7cdfa7362224b859e12181c777`. All ten numbered statements have matching Lean declarations in the main sources and the original A–F package. This is a statement review. The combined kernel replay and axiom reports are separate checks.

Import `MBridgeSupport` and `MBridgeApplication` for these rows. Unless a different namespace is shown, prefix the declarations in the tables with `MainPaper.`. The predicate `AppendixA.Estimator` requires measurability and at most linear growth.

## Comparison

| Target and TeX label | Lean declarations | Scope checked |
| --- | --- | --- |
| 4.4 `lem:binary-comparison` | `TwoActions.minimum`, `TwoActions.minimum_extended`, `TwoActions.unmasked`, `TwoActions.density`, `TwoActions.domain`, `TwoActions.binary_comparison` | The masked two-action minimum is attained, including for the extended loss over measurable estimators. The paper uses both masking exponents equal to one. For nonnegative masking constants and positive squared distance q, the domain includes equality in max(c₁ exp(−L), c₂ exp(L)) ≤ exp(q/4). Joint concavity and strict increase at fixed L hold there. |
| 4.5 `lem:weight-change` | `TwoActions.weight_change`, `TwoActions.convolution`, `AppendixB.Weight.gaussian_eq` | Positive distance and arbitrary real L. The general positive even factor has twice differentiable logarithm with second derivative at least −κ, κ > 0. Integrability at the shifted argument implies integrability at zero. The Gaussian case gives equality. |
| 4.6 `lem:separation-test` | `Separation.second`, `Separation.comparison`, `Separation.Criteria.separation_test`, `Separation.Criteria.minima`, `Separation.Criteria.components` | The exact Gaussian constant applies for λ > 1. The interval comparison allows λ > 0, interior derivatives and continuous endpoint traces. Strict convexity uses 0 < δ ≤ R, δ < π/√λ, λp < cλ, and both equal-weight prices above 2p. R is the maximum distance. |
| 4.7 `prop:translation` | `Translation.translation`, `Translation.risk_translation`, `Translation.pooled_band` | Both signs of the displacement, including zero and t² = 1/2. The estimate gives t² − t⁴ without an additive error. The auxiliary weighted identity assumes a measurable weight in [0,1], almost-everywhere positivity of the denominator and integrability of the weighted quotient. |

The adjacent statements `eq:pair-support` and `eq:one-test` use `AppendixB.PairSupport.formula`, `AppendixB.PairSupport.minimum`, `MainPaper.TwoActions.one_test` and `MainPaper.TwoActions.one_test_equal`.

## Benchmark

The benchmark uses standard Gaussian noise and control coefficient 1/25. For 6.3, 6.4 and the low-cost part of 6.6, the joint state and action law has the benchmark first marginal. Its fitted-receiver cost is strictly below `AppendixABCD.Jfail`. The sender may randomize. The bound itself gives the finiteness needed in `AppendixABCD.joint_branches`.

| Target and TeX label | Lean declarations | Scope checked |
| --- | --- | --- |
| 6.1 `lem:gaussian-separation` | `Benchmark.separation` | Strict convexity for endpoint risks ≤ 46/135 at distance ≤ 3.60. The 0.34 sublevel components are closed intervals of length < 1.50 with distinct components separated by > 3.60. |
| 6.2 `prop:two-minima` | `Benchmark.two_minima`, `Benchmark.rounded`, `Benchmark.exact_minima` | The retained ordered site family exists. The empty list and each realization of a nonempty family are covered. Every draw is admissible and the expected adjusted cost is at most the restricted integral. The attained minima are 0.1665333834297198835 over all paths and 0.1670340399629289185 over failing paths. |
| 6.3 `thm:path-localization` | `Benchmark.path_localization`, `AppendixD.Location`, `AppendixD.Row`, `AppendixD.ExteriorLow` | Centers on both sides beyond ±7.50. All four rows for windows 0, 4.75, 6 and 7.50 use strict spacing and inclusive risk bounds. Risk ≤ 0.11 through modulus 10.90 and ≤ 0.13 at the first exterior centers through modulus 11.85. |
| 6.4 `cor:middle-centers` | `Benchmark.middle_centers`, `Benchmark.nearest_neighbors`, `Benchmark.Neighbors` | Two or three central centers, including both signs. Any nearest center, including either in a tie, has modulus < 3.50. Both gaps are in (6.03, 7.35), both neighbors have modulus < 10.85, and the three risks are ≤ 0.11. |
| 6.5 `thm:single-switch` | `Branches.single_switch` | For any estimator, a distinct stationary pair with risks ≤ 0.17 and distance ≤ 8.06 gives one switch for every pointwise best response and exactly two minimizing actions there. The bounds 0.59 and 0.31 hold throughout. The refinements 0.45, 0.27 and 0.43 apply on the closed spacing range [5.70, 7.70] with the stated 0.11 low-risk condition for 0.43. |
| 6.6 `thm:central-branches` | `Branches.central_branches`, `Branches.CentralProfile`, `Branches.Piece.smooth`, `Branches.Piece.endpoints`, `Branches.joint_optimal_version` | The first exterior centers delimit four or five analytic increasing branches. Slopes are strictly between zero and 0.266 through one-sided endpoints. There are exactly two minimizing actions per switch. Jumps exceed 5.03 and the two flanking any nearest center exceed 5.43. For an optimal law, the monotone representative agrees almost surely and has the same fitted receiver. |

## External premises

The last assertion of 6.6 uses a feasible measurable pair of cost strictly below the failure threshold. For a deterministic optimal pair with any measurable receiver, `MainPaper.Branches.arbitrary_receiver` gives the version under the feasible cost premise ≤ 0.16692231009566. The sharper numerical premise for `MainPaper.Benchmark.relative_cost` is cost < 0.166922310095540648. The proof of that feasible cost remains outside this package.

`AppendixABCDE.minimizer_lower` proves the lower bound 0.1669091 for a given measurable minimizing pair. Extending it to all policies via `AppendixABCDE.all_policies` or to randomized senders via `MainPaper.Benchmark.joint_lower` uses classical attainment as an explicit input. The existence proof remains separate.
