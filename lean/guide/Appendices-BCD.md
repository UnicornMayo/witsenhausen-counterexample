# Appendices B, C and D

The target is `8ed63d68f523ed7cdfa7362224b859e12181c777`. See also the [Bellman and interpolation checks](Grid.md) for the revised Appendix C.

## A.1 interface

`WitsExt.Site.Data` from XSite and XJoint supplies the local cost and the three concavity results. [Site transfer types](../reports/interfaces/InterfaceSite.txt) connect the general A.1 results to the path theorem.

| Passage | Lean declaration in GridTransfer.SiteLink | Conditions and conclusion |
| --- | --- | --- |
| `eq:localsite` on a grid | Prices.joint, Prices.path, Prices.original, Prices.rounded | Each original site carries its own type data during rounding. The cap test is L + aη² < c. The shift is affine on a convex cell containing the rounded positions. W is concave in the level and bounded below in displacement for the levels between the two risk knots. The total extension of the mark outside that interval uses one endpoint. The two equalities show that this never changes an evaluated price. |
| From the displacement estimate to B | Conditions.model | Uses Data.local_cost. The displacement test is needed at a minimizing action only when H is below the cap. Every original site has a finite price and every omitted price is at least the cap on I. |
| From the actual price to C.1 | Prices.mesh, site_error_int, transfer | At rounded sites only the site's own price needs a nodal check. Elsewhere the incident tests apply. The weighted density is positive and at most the translated unit Gaussian. Thus a measurable estimator of at most linear growth has finite weighted loss. |

## B — Cost bounds between sites

See [InterfaceB](../reports/interfaces/InterfaceB.txt). These declarations are under `WitsExt.Gap`. The main projection results come from the checked MProjectionMain dependencies.

| Source in gaps.tex | Lean declaration | Scope |
| --- | --- | --- |
| B.1, location of a minimizing action | Incident, SameInterval, Sites, location | Finite retained set, possibly empty. A site equal to x belongs on its right interval. Sites cover the connected components of the sublevel set. The diameter and separation conditions, the local price bound within d₀ and the omission test are explicit. Every minimizer satisfying the strict premises has risk above c, stays in the same interval, and is farther than d₀ from both incident sites. |
| Existence and finite real infimum | bounded_cost, minimum_exists, Minimizes.value, value_concave | Nonnegative risk and a > 0 give a lower bound. For continuous risk the minimum exists on a compact interval. H minus ax² is concave. |
| Binary comparisons | minimum, formula, physical, centered, full, B_le | The binary optimum uses the main harmonic minimum. Translation and reflection give the physical distance formula for any measurable even observation weight in [0,1]. Weights may vanish. |
| Projected price and addition | project_le, projection_price, adjacent | Uses the main dual bound and projection split. Loss integrability is required at the relevant points. The growth assumption in the physical specialization supplies it automatically. |
| Arbitrary families and radii | Family.bounded, Family.lower, Family.projected_bound, Family.radius, Radius.between, gap_criterion | The index type may vary with the site. For nonnegative budgets every price is bounded above by d². The empty supremum uses Lean's real convention of zero and is handled separately. Below the cap, the projected price gives the chosen radius bound, and the two incident bounds add. The line test beyond d₀ remains an input. |
| `eq:weight-transfer` | weight_transfer, weight_lower, old_pair | For strictly positive weights the reciprocal identity and its integrated consequence hold with the stated bound on the correction. The original positive pair formula is recovered. |
| Simplified rule after `eq:gap-lower-bound` | distance_charge, Between.walls, Between.open_gap | Uses λ > 0 and λ² ≥ 4a(C̄−c) for the wall comparison. A minimizing state below the cap and both local prices forces a gap strictly larger than the two radii plus (2c−C̄)/λ. |

## C — The Bellman comparison on a finite grid

See [InterfaceC](../reports/interfaces/InterfaceC.txt). The declarations are under `GridTransfer`.

| Source in paths.tex | Lean declaration | Scope |
| --- | --- | --- |
| Common draw | common_grid, grid_draw, gap_draw, Draw.bounds, Draw.variance | A finite uniform-threshold representation from arbitrary real positions and a positive step uses the archived common_draw and adjacent. The same law works for each position and every pair. The independent risk levels use markLaw. |
| Minimum at a fixed state | Path.round_min, Path.hit_inside, Path.stable, Path.site_avg, Path.feasible | Follows one active term. The cap, site, interval, rays and empty list are included. Radii may shrink and an uncertain cap may be discarded. Open gaps survive because g ≥ η. |
| `eq:rounding-moment` | AdjacentRatio.bound, moment_from_table, rounding_moment | Positive weights at a fixed label. Comparing neighboring integer entries both ways suffices for any ν ≥ 0. |
| `eq:damp` | Kernel.taylor, Kernel.endpoint, overlap, credit, midpoint | Arbitrary step and variable curvature bounds. The log density includes the squared spacing. The common nonnegative multiplier may be zero. Both derivatives must exist with the stated curvature bound along the segment. Full and reduced integrals are integrable. |
| Relative quadrature bound | Strip.coefficient, Strip.lattice, Relative.cut, relative_quadrature, finite_credit | Arbitrary positive step and strip width, variable relative constant and any finite integer sample set. The proof reuses the archived contour shift and generalizes its Fourier series estimate. A Gaussian cutoff tends to one and removes the auxiliary polynomial decay requirement. Only real-axis decay is needed in the public theorem. The kernel must satisfy the explicit analyticity, nonnegativity, integrability and strip hypotheses. The analytic kernel may be a minorant of the reduced integrand. |
| Signed prices | Book.compare, Matched.binary, Matched.exact_nonpos | Covers the covariance at each endpoint of a risk interval. A deduction may exceed the maximum needed. The exact overlap is the main binary harmonic cost in midpoint coordinates. Its signed sum is nonpositive by adjacent projections at the estimator. |
| Nodal interpolation | Path.linearMesh, Path.mesh_tests, Path.pointwise, Path.RoundedSites.closed_tests | Barycentric interpolation within a cell with no interior rounded site. At a site the one-price nodal check suffices by local dominance. |
| C.1, `prop:grid-transfer`, `eq:rounding-margin` | grid_transfer, grid_transfer_estimator, physical_grid_transfer | The abstract comparison takes an integral bound. The estimator variant derives the signed comparison. The physical variant also derives active terms from B and integrability from the finite mesh. Use the restricted measure on I of mass at most one, nonnegative downward hat weights and nodal floor −q. The deduction q(1−Wtot) + a(η²+h²)/4 is charged once, independently of path length. |
| Empty and zero-overlap costs | empty_bound, empty_transfer, Exterior.split_cost, Exterior.zero_edge | The empty cost is c times the rounded mass before deduction. For a zero-priced uncapped gap with disjoint radii, the stated local inequalities give the sum of the exterior costs minus the empty cost. The site nodes belong to vertices. |
| Spacing interpolation | interpolate_gap, spacing, Path.spacing_bound, margin_specialization | Any lower price table on integer spacings suffices. The path theorem averages over the joint state of position and marks. The special margin evaluates to 0.00002720399. |

C.1 is a transfer theorem. Its inputs include a valid grid with separation before and after rounding, actual derivative and damping bounds, admissible charges, downward masses and valid nodal lower prices. The proof constructs the common draw and gives sufficient finite-price tests. A new numerical table and a full numerical instantiation are outside this extension. No Bellman result is assumed by the estimator comparison itself.


## D.1–D.3 — Risk, separation and branch slopes

See [InterfaceD3](../reports/interfaces/InterfaceD3.txt). For D.1, `prop:contact-moments`, the archived declaration is `AppendixD.contact_claim`. The one-switch setup in `sec:short` uses the archived `short_sharp`, `single_switch` and `Tie` results. The D.2 variance estimate `lem:tilted-tail` is an input to the slope theorem. The archived strict variant and the contact wrapper are references to the original release. Only imports reached by this extension are counted in the local replay.

| Source | Lean declaration in AppendixD.Variable | Scope |
| --- | --- | --- |
| eq:slow-loss | q, D, I_eq, J_eq, delta_eq, fees_bdd | The integrals under the tilted law are proved equal to the q-weighted integrals under unit Gaussian noise. Nonnegative width includes zero. The supremum over the closed interval is bounded above. |
| eq:slow-restricted | slow_restricted, action_law, kernel_identity, curvature_eq, isolated | Any probability law on ℝ with a measurable action and positive-mass conditioning event. The identity signal gives the action-law statement. Exterior separation is almost everywhere, with k on the right and l on the left. λ ≥ 5/4 and both gaps exceed twice W. No second moment assumption is needed. |
| lem:tilted-tail | AppendixD.Trunc.tilted_tail and tilted_tail_strict | Archived truncated-normal estimates. |
| lem:slope-separated | two_costs, branch_curvature, slope_separated, segment_slope | At λ = 5/4 and W = 1.17 the new δ sum is strictly below 0.032 for gaps 3.60 and 4.75 in either order. The new curvature proof feeds the slope argument using the archived diameter, state variance, exponential tilt and scalar estimates. Segment.model supplies the Short fields from the branch and Response assumptions. |

The finite-real comparison uses the actual fitted estimator, with its kernel identity derived by integration by parts. The proof treats zero exterior mass without normalizing the exterior.


## D.4–D.8 — Replacement and continuation

See [InterfaceD4](../reports/interfaces/InterfaceD4.txt) and [the type and dependency check](../reports/interfaces/TypeMatch.txt).

| Source | Lean declarations under AppendixD | Scope |
| --- | --- | --- |
| Half-line replacement | HalfLine.Optimal, HalfLine.Optimal.intervene, HalfLine.replacement | Finite state law of finite second moment. Any a > 0, cutoff with positive tail mass and any replacement offset. The pointwise lower bound at the cutoff represents H(l) ≥ a w². Joint integrability, the overlap penalty and the zero-prefix case are proved. The excess law is the conditional pushforward and the added action measure is an actual point mass. |
| lem:point-addition | Overlap.order_iff_ratio, ordered_means, ordered_means_extended, point_addition, ordered_support_corollary | Ordered fitted means suffice, allowing overlap of supports. Both measures are finite and nonzero. Real formulas for integrable exponentials and extended formulas including divergent moments. |
| Old support-based statements | Overlap.ordered_via_means, ordered_extended_via_means, ordered_support_corollary | Lean checks the exact types of the earlier ordered, ordered_extended and ordered_laws. Each new proof uses the ordered-mean result. All old proofs remain available. |
| eq:two-mills | two_mills_strict | The archived estimate remains in use. |
| lem:forced-switch | forced_switch, Force.excluded | Archived displacement and comparison cover the inclusive range 7.50 to 25.22. |
| lem:switch-mass | Switch.mass_bound, first_low, first_high, second_low, second_high | The general mass estimate and the four numerical uses are archived inputs. The archive also provides mass_measurable and score_optimal in DScoreSharp, included in the full replay. |
| lem:recognize | Inclusive, recognize_inclusive, recognize_at_switch | The incoming branch may have y = 7.50. The strict old induction predicate embeds by Incoming.inclusive. The theorem keeps the same small-risk and incoming-jump conditions. |
| prop:retain, eq:recon-33 | Junction.sharp, Exterior.sharp, Chain.sharpen, Ray.sharpen, Continued.sharpen, retain_strict | StrictLink retains Link and proves 4.90 < d < 8.26. The upgrade uses both adjacent centers and the signed mean bounds. It does not infer this from the weak Link interval alone. StrictChain records inward radii in (2.08,4.35). The branches, at most two additions, switch locations, and terminal conditions remain on both rays. |
| eq:branch-means, eq:exterior-mean, eq:failed-step | Interior, Exterior, Retained.ae, Last | Retained witnesses carry the length, spread and strict variance bound. Initial radii follow from the two central tie distances, and Last carries the stopping comparison. |

HalfLine.Optimal states the finite-cost comparison against all measurable admissible alternatives. The sender and estimator are supplied. The proof does not assert existence. In D.7 and D.8, Response, Force.Optimal, Location and the branch witnesses carry the optimum, fitted-estimator, best-response and location hypotheses that the statements require. The strict continuation theorem is an upgrade on the same branch data. It retains the archived count and endpoint tests. The earlier numerical witnesses and switches have not been replaced.

