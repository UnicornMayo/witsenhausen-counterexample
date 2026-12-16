# Computational record

## Checks for Appendix G

Use the [environment and commands](../README.md) from the project root. The following runs passed on 15 December 2026 in Bangkok using macOS, Python 3.12.16, python-flint 0.9.0 and a C++17 compiler with assertions, signed overflow trapping and the undefined behavior sanitizer. The [guide](Guide.md) connects these computations to the analytic estimates.

| Command after `python3 -B` | Role in the proof | Recorded output |
|---|---|---|
| `checks/run.py --value` | Feasible cost, ordering, entry estimates, the three prices and shared scalar data | [Value.txt](Value.txt) |
| `verification/Phase.py .` | One set of 61 updates for both source comparisons and the four-rank brackets | [Phase.txt](Phase.txt) |
| `verification/continuation/Continue.py` | Two occupation points and three switch comparisons | [Results.txt](continuation/Results.txt) |
| `verification/central/Run.py` | Panel and pair bounds, four positivity tests and negative directions | [Receipt.txt](central/Receipt.txt) |
| `checks/run.py --shifted` | Primitive, selection, eight switches and the early changes of law | [Shifted.txt](Shifted.txt) |
| `verification/Applications.py` | Label reading, recovery and contact estimates, with the separate asymmetric example | [Applications.txt](Applications.txt) |
| `verification/Matrices.py .` | Trial speed, the class estimate with four central weights and conversion to the reading | [Matrices.txt](Matrices.txt) |

The [manifest](manifest.sha256) lists 176 computational inputs. Its SHA-256 digest is `23bd699c16e4e30f9c81975b71ce4d4cc432784002ff14ce72cd5988fe15f5bc`. The driver checks the digests and copies its inputs to a temporary directory. The [second manifest](additional.sha256) covers the remaining distributed files except itself. Rebuilding a PDF can change its checksum even when the mathematics is unchanged.

## G.1. The unrestricted value

Line numbers refer to [Value.txt](Value.txt). The difference of the published endpoints is $1.42458095951\times10^{-22}$.

| Lines | Role in the argument |
|---|---|
| 1–19 | Check the inputs and regenerate 34,205 integers. At each of 109 spacings six masked prices give lower bounds at 73 ratios. The reflected search uses 47,196,160 short transitions. The least violating price after deductions is .166934107857570737. |
| 21–44 | Early trial and the two occupation gains above .00099 and .00401. |
| 45–80 | Continuous prices, stationarity, spacing, persistence and physical inputs. See [Phase.txt](Phase.txt) for the joint reconstruction with the larger allowances. |
| 81–146 | Tilt, common-report estimates, separation and four corners of each departure row. |
| 147–197 | Two affine bounds from binary chords and ordered occupation comparisons. |
| 198–260 | Contact positions, slopes, terminal lengths and transfer to the outer measurements. |
| 261–296 | Compact pair calculations, displaced inward price, ray corrections and switch ranges. For the switch tests see the [continuation record](continuation/Results.txt). |
| 297–402 | Corrected costs on 65, 11 and 8 nodes. The thirteen-panel lower line has slope greater than $1.08459\times10^{-7}$ in squared displacement. |
| 403–411 | Residual, scalar bounds and trial membership for G.2 and G.3 using the same last eight samples. |
| 412–420 | Compatibility of nested panels at a common phase. |
| 421–471 | Trial inputs, feasible upper bound, exact endpoint difference and retained coefficients. |

The [trial calculation](central/Receipt.txt) gives three least pivots above .1376, .0622 and .0259 for nine groups. Deducting the two outer pair bounds gives a single matrix with least pivot above .0233 for thirteen groups and its eleven-group restriction. The unpenalized central direction has value below −3.55 in the short trial and below −4.16 in the two longer trials. These are statements about the quadratic lower estimate. The contact and truncated mean checks in [Applications.txt](Applications.txt), lines 10–16, also enter the value proof.

## G.2. Recovery on the whole line

[Phase.py](Phase.py) uses the five sets of perturbation allowances from [shifted.py](../checks/shifted.py). Setting the perturbation to zero covers the Gaussian source. [Shifted.txt](Shifted.txt) records the additional tests for selected policies. Its eight-switch reading has sender and receiver bounds $6.30\times10^{-9}$ and $1.03\times10^{-8}$.

[Applications.txt](Applications.txt), lines 1–6, uses the four central ranks. Keeping $.08$ at the trial gives $K_\perp<4888$. The bounds for the matched trial are $6.05\times10^{-9}$ and $9.67\times10^{-9}$. The corresponding bounds are $6.07\times10^{-9}$ and $10^{-8}$ for every profile of the measured class at the same reading with retained cost at most that of the trial, extended by $A$. Lines 7–9 concern the independent [asymmetric example](../extensions/Example.pdf).

## G.3. Uniqueness and growth

The [class calculation](Matrices.txt) checks the four-cut penalty .48 on arbitrary admissible chords. Its least pivot exceeds .029. This bound concerns the elimination procedure. Along the trial, [Scalar §2](../Scalar.pdf) obtains the mixed and diagonal estimates from the gradient and value bounds by centered differences. The [shared calculation](scalar/phase_debit.py) verifies the price coefficients, membership and numerical inequalities in that proof. The analytic extension and transport estimates are proved in the text.

## Reproduction and earlier checks

| Command after `python3 -B` | Purpose | Output |
|---|---|---|
| `checks/run.py --manifest` | Authenticate the computational inputs | [Manifest.txt](Manifest.txt) |
| `checks/run.py --all` | Extended calculations, including the former reconstruction and switch brackets | [Extended.txt](Extended.txt) |
| `checks/run.py --uniform` | Earlier coefficient matrices | [Uniform.txt](Uniform.txt) |
| `checks/run.py --stability` | Earlier weighting for the stability comparison | [Stability.txt](Stability.txt) |
| `verification/scalar/trial_tangent.py .` | Earlier derivative calculation along the trial | [trial_tangent.txt](scalar/trial_tangent.txt) |

The extended run supplements the seven commands above. The former standalone [scalar price record](scalar/phase_debit.txt) is archived. Its current replacement appears in lines 403–411 of the value run. The [additional audit](../audit/Review.md) has its own [record](../audit/Replay.txt). The rational audits of label velocities and descent constants are [recorded separately](../audit/Local.txt). Alternative estimates on the same inputs cannot be added.

## Limits of the checks

The routines verify inequalities on their specified domains. Ordering, overlap, existence and selection of minimizers, couplings, and changes of law require the written arguments. A repeated run checks reproducibility. The article makes no claim of formal verification.
