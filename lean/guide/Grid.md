# Appendix C and the Bellman sweeps

The formulas for the exponential moment, damping and path margin are unchanged. The revised text specifies the vertex correction at both neighboring levels, puts the single deduction outside the expectation and adds the growing-prefix condition after Proposition C.1. The proof below connects the actual forward and backward sweeps to the spacing test.

| Passage | Lean result | Scope |
| --- | --- | --- |
| Common position draw and risk labels | `GridTransfer.common_grid`, `Book.compare` | Independent label draws, common position draw. At each endpoint the deduction covers one quarter of the product of the two changes in weight and risk. The maximum over neighbors suffices. One level gives zero product. |
| Fixed-state, moment and damping arguments | `Path.round_min`, `moment_from_table`, `credit` | One minimizing term is followed. Weight ratios apply in both directions with nonnegative ν. The midpoint signs and both endpoint inequalities use the same multiplier. |
| Finite samples | `relative_quadrature`, `finite_credit` | Nonnegative integrable analytic kernel on the strip with the stated relative bound. Real-axis decay suffices. A nonzero kernel forces B ≥ 1. For the zero kernel the integral and finite sum both vanish. Taking B ≥ 0 keeps the displayed real quotient defined even then. |
| Proposition C.1, prop:grid-transfer | `rounding_margin`, `rounding_margin_exact` | The margin q(1−Wtot) + a(η²+hₓ²)/4 is deducted once outside the expectation. Either the charged values or exact nodal costs may carry the floor. In the latter case nonnegative rounded masses permit arbitrary further downward rounding. |
| C.1 applied to an estimator | `physical_grid_transfer`, `expected_raw` | The former derives the active terms and continuous estimate from the local model and common estimator. The latter moves the deterministic deduction outside the expectation. |
| Zero-overlap split | `Exterior.ZeroGap.factor` | Uses `Exterior.zero_edge`. Nonoverlapping radii, nodal local bounds, zero overlap price and charges with the site nodes assigned to vertices give the exterior sum minus cWtot. |
| Growing prefix | `Bellman.Sweep.Prefix.forward_update`, `sweep_eq`, `GridTransfer.Exterior.zero_prefix_forward` | A cached minimum over successive source blocks, including empty blocks, returns exactly the ordinary forward values. Singleton offers and all remaining predecessors stay in the update. The growth premise is explicit. |
| Recovering the original spacing | `exact_interpolation`, `BellmanLink.draw_bound`, `BellmanLink.spacing_from_sweeps` | The expectation equals linear interpolation at the mean. For each realized integer spacing, the table is the infimum of the finite set of two-sweep edge scores minus the one path deduction. The realized edge supplies membership. No claim is made about an empty spacing class. |

Except where qualified, table entries use the namespace `GridTransfer`. The [type report](../reports/interfaces/Grid.txt) lists the exact hypotheses. The earlier [B–D map](Appendices-BCD.md) describes the geometric, projection and kernel inputs.

## Numerical application

The spacing theorem requires each draw to give an admissible graph path through the tested pair with matching integer spacing and raw cost no greater than the rounded comparison. This is the explicit `Realizes` input. The upper bound takes the conclusion of `grid_transfer` or its estimator version. This package proves the general transfer and algorithm. It does not regenerate specific numerical graph data.

