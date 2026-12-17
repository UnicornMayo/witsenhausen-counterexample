# Gaussian tests in Theorem 4.1

The index type is any finite type. Each test specifies a real action, a measurable weight taking values in [0,1] and a natural derivative order. One measurable estimator of at most linear growth supplies all coordinates. Each weight stays fixed under differentiation.

| Manuscript assertion | Lean declaration in MainPaper.Gaussian |
| --- | --- |
| Weighted risk and all derivatives | `weighted`, `Test.value`, `Test.tower`, `Test.derivatives` |
| Convex closure | `split_integral`, `convex_moments`, `convex_tests` |
| Integrable quadratic formula for every signed combination | `expansion` with `base` the value at zero |
| Extended quotient, including 0/0 and nonzero numerator over zero | `quotient_zero`, `quotient_singular`, `quotient_positive` |
| Infimum over admissible estimators | `gain_iff`, `infimum_nonnegative`, `infimum_negative`, `infimum` |
| All supporting inequalities characterize the closure | `mem_iff` |
| Theorem 4.1 in one statement | `gaussian_tests` |
| The pair (1,1) lies in the closure and is unattainable | `closure_needed`, using `Obstruction.tests` |
| Equation eq:major and its exact error | `major` |
| Integrated consequence when the displayed majorant is integrable | `majorant_bound` |

The proof uses finite-measure splits and approximation in L¹ for convexity. A single measurable split works for the entire vector. The coefficients `A` and `B` include the density. Dividing by the strictly positive reference density gives `C₂` and `C₁`. The infimum lives in `EReal`. It equals minus infinity when the quadratic coefficient is negative on a set of positive measure or the nonnegative quotient integral diverges. The auxiliary integrated bound requires integrability of its majorant. Theorem 4.1 itself has no such hypothesis.
