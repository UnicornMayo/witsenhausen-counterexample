# Why the optimality gap can be smaller than 9.21 × 10⁻²⁶

**The precision comes from bounding the remaining cost on two rare Gaussian tails.** The argument first bounds the cost on a central interval, then proves how much more any minimizing policy must pay. The second step accounts for over 99.93% of the difference left by the first. High-precision arithmetic lets us preserve that gain when we subtract two nearly equal numbers.

This is a **conditional, computer-assisted bound** for Witsenhausen’s original parameters. The [localization argument](Localization.pdf) explains why every minimizing sender enters the measured class. The [seven-page proof](Proof.pdf) then derives the exterior inequality. The [audit map](localization/README.md) records the analytic inputs that the interval programs use. All links below refer to files in the extracted certificate package.

## What the digits mean

The initial state is $X\sim N(0,25)$, the sender chooses the action $V$, the observation is $Y=V+Z$ with independent $Z\sim N(0,1)$, and the total cost is $0.04\,\mathbb E[(V-X)^2]+\mathbb E[(V-g(Y))^2]$. Let $J_*$ be its minimum and let $J(A,g_A)$ be the cost of the explicit nineteen-panel sender with its fitted MMSE estimator. The claim is

```text
L = 0.166922310095540647682618176
U = 0.166922310095540647682618268095951

L < J_* ≤ J(A,g_A) < U
```

The endpoints agree through 24 decimal places. Their exact difference is **9.2095951 × 10⁻²⁶**. This bounds how much any policy can improve on the specified feasible policy. The interval alone determines neither the exact improvement nor uniqueness.

## Why the remaining uncertainty is so small

For a minimizing sender $S$, restrict the state to $I=[-48.78,48.78]$, retain the original Gaussian mass, and fit the receiver again on that interval. The [archived thirteen-group comparison](retained/sections/value.tex) bounds this restricted cost from below by

$$
L_0=0.16692231009554064768247581
$$

plus nonnegative terms measuring errors in the trial displacement, switch probabilities and actions. The feasible ceiling leaves $U-L_0=1.42458095951\times10^{-22}$. The separate shorter proof in [current/](current/README.md) has a different lower bound. Its gains are never added to $L_0$.

The boundary lies 9.756 standard deviations from zero. The total probability outside $I$ is

$$
\Pr(|X|>48.78)=2\bar\Phi(9.756)\approx1.73878\times10^{-22}.
$$

This probability explains the scale. It cannot bound a cost on its own, since squared errors can be large on rare states. The proof uses the exact identity

$$
J_*=J_I(S)+\int p_I(y)\big(g(y)-g_I(y)\big)^2\,dy
+\int_{I^c}\big[0.04(x-S(x))^2+e_g(S(x))\big]\,dG(x).
$$

Here $J_I(S)$ is the refitted cost on $I$, $G$ is the state distribution, $g$ is the full fitted estimator, $g_I$ and $p_I$ are the fitted estimator and observation density for the restricted group of states, and $e_g(v)=\mathbb E[(v-g(v+Z))^2]$. The middle term measures the cost of using the full estimator on the retained states. It follows by expanding the square around the conditional mean.

## How the proof counts each contribution once

1. **Keep two parts of the action error separate.** On each outermost retained group, the mean square of the action discrepancy equals its variance plus the square of its mean. Reserve the latter for the exterior estimate. The remaining nonnegative terms constrain the group means, variances and switches in [Residual.py](Residual.py).
2. **Bound every possible departure.** Close to the last group, the neighboring group pulls the receiver’s estimate inward. Two tangent inequalities give a quadratic lower bound on risk. Farther away, the receiver must balance errors on the retained group and the distant action. Assign the squared positive part of $g-g_I$ to the right and the squared negative part to the left. On each side the allocation weights integrate to at most one. The argument allows different behavior on the two sides.
3. **Use the first pass to narrow the hypotheses for the second.** Let $E$ denote the sum of the remaining nonnegative terms and $C$ the combined exterior contribution, including the reserved squared mean errors. Then $L_0+E+C<J_*<U$. A lower bound $C_1$ on $C$ implies $E<U-L_0-C_1$. That gives tighter measurements and a stronger bound $C_2$ on the **same** contribution. Only $C_2$ enters the final lower endpoint.

The [proof, pages 5–6](Proof.pdf#page=5) covers each interval between tested endpoints using concavity and affine lower bounds. The last case includes arbitrarily late departure or no departure. Discarding the remaining nonnegative cost after state magnitude 54.40 weakens the lower bound safely. No finite cutoff is imposed on the original problem.

## Why a switch tolerance of 0.016 does not cost 0.016 in the value

The occupation proof first places every minimizer inside an allowed class. The joint solver solves no point equation for the optimizer. It intersects necessary inequalities while preserving every physical solution in its starting range. A switch tolerance of 0.016 is a hypothesis of the cost comparison, with slack checked against the allowed mass and action bands. It is never subtracted from the lower bound.

Inside that class the cost inequality keeps a positive quadratic in the common displacement, the switch rank errors and the action errors. A feasible upper bound now constrains those errors much more tightly. The first tail calculation tightens them again. This implication explains why the early geometric estimates can use modest precision while the final cost needs much higher precision. A failure of the entry argument would invalidate the implication, even if all the final decimals were computed correctly.

## The entire subtraction can be checked with integers

The table uses deliberately rounded **lower** bounds on $C$ tested by [Rays.py](Rays.py). Each row starts from the same $L_0$.

| Information used | Lower bound on $C$ | Upper bound on $E$ from $U-L_0-C$ |
|---|---:|---:|
| Retained comparison alone | 0 | 1.42458095951 × 10⁻²² |
| First pass | 1.42319569 × 10⁻²² | 1.38526951 × 10⁻²⁵ |
| Second pass | 1.42366393 × 10⁻²² | 9.1702951 × 10⁻²⁶ |

The first pass brings the remaining budget below $2\times10^{-25}$. For example, the [measurement estimates](Residual.tex) narrow the possible switch into the sixth group on either side from $(40.3685,40.3748)$ to $(40.37154,40.37179)$ in outward coordinates. This tighter range is one input to the second pass.

The second pass gives $L_0+C_2=0.166922310095540647682618176393$. Rounding this down to $L$ leaves **3.93 × 10⁻²⁸** of slack. The displayed gap $U-L$ is therefore slightly larger than the last entry in the table.

Run this with ordinary Python and assertions enabled. Each integer represents units of $10^{-33}$. This checks the decimal deductions given the input inequalities.

```python
U  = 166922310095540647682618268095951
L0 = 166922310095540647682475810000000
L  = 166922310095540647682618176000000
C1 = 142_319_569_000
C2 = 142_366_393_000

assert U - L0 == 142_458_095_951 < 142_500_000_000
assert U - L0 - C1 == 138_526_951 < 200_000_000
assert U - L0 - C2 == 91_702_951
assert L0 + C2 - L == 393_000
assert U - L == 92_095_951 < 92_100_000
```

## Why numerical error does not consume the margin

- **Feasible cost.** [Upper.py](current/checks/Upper.py) bounds the errors from state integration, observation integration and the omitted states. It checks that their sum is below $10^{-37}$ and adds it before testing the ceiling $U$. The [replay](logs/Central.log) lists all three terms. This error estimate applies to the upper bound alone.
- **Retained cost.** The [archived interpolation argument](retained/sections/certificates.tex) includes a uniform approximation error between sample points. The [retained calculation](logs/v13.log) reports a thirteen-group uniform price error below $9.47\times10^{-29}$ and a corrected lower intercept above $L_0$. That error has already been allowed for in the lower bound.
- **Exterior calculation.** The measurement check uses 384-bit arithmetic. The main exterior run uses 192 bits and the alternate run uses 224 bits. Arb carries enclosures through the calculations. The proof separately controls integration, truncation and interpolation errors. A printed interval radius describes the enclosed calculation, and cannot detect a missing mathematical term.

The [heat expansion and Arb integration](logs/Rays.log) and [finite Gaussian sum and real Taylor quadrature](logs/Alternate.log) give respective gap bounds of approximately $9.170254560306827\times10^{-26}$ and $9.170254560306868\times10^{-26}$ before the conservative rounding above. Both clear the same stated thresholds. Their agreement is a cross-check. The guarantee rests on one-sided inequalities that each method verifies.

## Scope of the audit

Both runs share the same reduction, coverage argument and interval library. The new [occupation audit](localization/H63/H63.md) and [reconstruction checks](localization/Joint.md) address the passage from an unrestricted minimizer to the [retained comparison](retained/verification/Guide.md). The original mass, reflection, and same signed parameter for eleven and thirteen panels are essential. The first page of [the exterior argument](Proof.pdf) displays how both signs of the estimator correction and both sixth-group mean errors are assigned once. The underlying analytic estimates, including the [required corrections](retained/proof/Addenda.pdf), remain part of the proof. An omitted cost deduction larger than the rounding slack could invalidate the displayed lower endpoint even if both programs agree.

The [replay instructions](README.md#reproduce) distinguish the complete calculation from the two exterior checks. Running `python3 -B verify.py full` in the specified environment checks the numerical implications. Formal verification of the analytic argument in a proof assistant remains open.
