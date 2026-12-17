# Appendix A, E and F coverage and source selection

Checked against revision `8ed63d68f523ed7cdfa7362224b859e12181c777`. The substantive changes to A.1 at `33363ed` and to the reference predictor and E.6 at `8749762` are present. The notation update at `8ed63d6` preserves these statements. The following map records source and statement checks. The joint build and replay logs determine the verification status of the combined release.

## Statement map

Names use the prefix `WitsExt` unless qualified with another project namespace.

| Passage | Entry points and scope |
| --- | --- |
| A.1, local price | `Site.Data.local_cost`, `finiteAt_iff_below`, `price_joint` and `Joint.clip` handle the real infimum and concavity with the displacement bound, fixed caps and affine shift on the relevant cells. The finite lower bound on W is explicit. `Site.finite_weighted_bounded` handles the weighted case including zero displacement. |
| A, risk and site selection | `Site.full_local`, `pooled_band`, `weighted_local`, `shift` and `estimator_type_one` cover the full and weighted estimates and the continuous inward shift. `Site.location_of_risk`, `joint_rounding`, `draw_bound` and `GridTransfer.SiteLink.transfer` connect these to B and C. |
| E.1 and E.2 | `AppendixE.Space.Bounds` records the outer spacing, midpoint and endpoint estimates. `AppendixE.Fit.Pair.refit` bounds the refitting gain with its mass and moment conditions. |
| E.3 | `SplitData.boundary_split` and `reflected_split` include zero and crossing edges. Forbidden stops give no finite offer. A lower cost bound, positive advance and a path to an allowed stop from each nonnegative mean ensure finite values. |
| E.4 | `Binary.binary_end` uses the Gaussian CDF at half the spacing for every positive spacing under the support and logarithmic mass constraints. `centered380` recovers the benchmark. |
| Reference predictor and E.5 | `Predictor.recenter`, `excess` and `minimizes` use the conditional mean and positive stiffness for minimization. Separately, `Variation.continuous_switch`, `average_identity` and `common_prediction` retain the Hilbert space remainder, common weights and positive definite denominator matrices. |
| E.6 | `AppendixE.End.cut_motion_hessian` and `cut_motion_scalar` include the box and scalar piecewise cases. The scalar exceptional set is finite. `Motion.cut_motion_hessian_stopped` permits zero charge for a fixed projection. The reference belongs to the box and the paper requires nonnegative bounds for positive-length initial intervals. |
| E.7 | `Continuation.Field.reference_continuation` allows arbitrary matching positive radii, variable profiles, group-specific cubic bounds and a nonpositive terminal correction. The source law and control coefficient remain those of the benchmark. |
| E.8 and E.9 | `Rank.hessian`, `cut_integral`, `Curvature.reserve`, `Spectral.sharp` and `AppendixE.Cubic.comparison` give the rank-two correction, curvature bounds and positivity test. |
| E.10 | `pair_test_domain` applies `mean_test` on the closed intervals −3.75 ≤ z ≤ 17 and 5.80 ≤ d ≤ 8.26 with the stronger E.1 lower bound at z ≥ 10. At zero it gives the left label and both right labels. `Chart.Conclusion` includes admissible switches, positive denominators and the strict comparison. No realized path is needed. |
| E.11 | `minimizer_lower` gives 0.1669091 at a measurable minimizing pair. `all_policies` takes classical attainment as a premise. `WitsRechecked.AppendixABCDE.stability` retains `AppendixE.Price.Conclusions`, including the joint predictor, spacing and switch terms, under a measurable comparison pair of cost at most 0.16692231009566. |
| E.12 | `Radius.spacing_law` and `cor_mid_law` include every radius satisfying the stated smooth assumptions. `cor_mid_rms_strict` uses a measurable competitor of cost strictly below 0.166922310095540648. It gives density-weighted RMS below 0.040 and strict continuation for the same regular representative at every nearest center. The auxiliary chain and observation witnesses are existential. |
| F.1 and F.2 | The archived `AppendixF.Post.polynomial_identity` and `polynomial_bound_unshifted` retain the polynomial posterior formulas. `Hermite.posterior_tail_moments` permits different truncation orders and support bounds by group. `Hermite.gain_moments` retains the second moments. `Overlap.normalized_moments` gives the normalized second and fourth moments. |

The separate existence theorem and the numerical feasible-policy certificate remain external. The feasible-policy premise enters the stability and RMS bounds. The lower bound for a minimizing pair itself does not require that premise.
