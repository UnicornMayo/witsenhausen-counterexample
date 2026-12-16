# Independent check of the separate 0.166911408 bound

The decimal follows from the current manuscript and its finite comparisons. I found no blocking error in this route. It uses a different localization and cost comparison from the thirteen-group estimate in the archived revision. Passing this check supplies no implication at the scale of the proposed nineteen-panel gap.

## Scope of the unrestricted comparison

In `current/sections/populations.tex` lines 123–152 the coercive control term forces tightness of a minimizing sequence of joint laws. For a weak limit, the three Gaussian convolutions of action monomials of degrees 0, 1, 2 converge pointwise since the integrands are bounded continuous at each fixed observation. The denominator stays positive. Fatou applied to the nonnegative posterior variance density gives lower semicontinuity. Quantile matching realizes a deterministic minimizer. Moreover, for any optimal joint law, the optimal estimator is the conditional mean. Minimizing the sender's cost with that estimator fixed gives the same value, since an improvement on a set of positive probability would strictly reduce the joint cost. The difference between costs at two distinct actions has strictly signed slope in the state. Thus the actions are ordered, and states with multiple best actions have disjoint open gaps containing rationals. Those states form a null set for the Gaussian source. This justifies choosing a monotone representative for *each* minimizer (`switches.tex` lines 25–52).

For the path comparison the two adjacent projections of the estimate at an interior site can incur loss only on opposite sides of its target. Adding the pairwise minima and subtracting the weighted risk estimates therefore makes a nonpositive correction to the lower bound for the actual list (`comparison.tex` lines 523–565). With the common rounding variable each gap moves by less than one mesh step. The site weight used before rounding is the expected drawn weight. The factor in `paths.tex` lines 85–95 covers the exponential moment of the gap perturbation times its endpoint weight, including the covariance with the location. The additional fee in lines 97–101 covers covariance with the risk label. The separate cap and distance terms in uncapped gaps contribute on disjoint arms. Long gaps give a pair of end costs less the empty cost. These facts are essential to the minimum over all lists.

I computed the Type 1 integral in `supplement-bellman.tex` lines 91–96 independently of the analytic estimates there. The integral divided by the positive displacement is bounded above by 0.510988038 on the finite rectangle, plus less than 0.000001 outside its observation range. For displacements up to 0.0005, the direct small-displacement estimates give less than 0.460001. See `weighted.py` for the proof, including tails. Thus 0.52 suffices. This avoids relying on all intermediate inequalities in S3.1.

## Integer graph

The independent generator uses Arb at 190 bits for Gaussian CDFs, densities and likelihoods. At each cubic it tests both endpoints and the smaller stationary root when present, using exact fractions for rational roots. I obtained the same 57,117 integers as `checks/Path.py`. My C++ sweep visited all 557,736,070 admissible directed edges, including the long gaps. It performs no pruning of rectangles of labels. It uses the single crossing of the capped arm prices, with the shape inequalities checked separately, and stops accumulating a sum of nonnegative terms once no minimum under test can change. I used signed-overflow checking.

| Minimum after the rounding deduction | Integer at scale 4 × 10¹⁸ |
|---|---:|
| All paths | 666133533718879534 |
| Span failure | 670407590313799669 |
| Tested gap of at least 200 | 669216139592311199 |
| Shorter tested gap failing a condition | 668136159851715674 |
| Gap ≤ 126 meeting [−4.75, 4.75] | 668196710636549222 |
| Gap 127 meeting [−4.75, 4.75] | 667610172197812812 |
| Gap ≤ 123 meeting [−7.50, 7.50] | 667737670677628146 |
| Gap 124 meeting [−7.50, 7.50] | 667430092894082035 |

For the last two rows the implementation tests the additional locations outside the tighter condition. The covered inner locations have the higher lower bound in the fifth row. The least failing path costs 0.1670340399629289185, above the feasible upper cost. This forces a passing draw at every minimizer. The four gap tests, by averaging over the two possible rounded lengths, imply the site bounds 6.341 and 6.156 used in the manuscript.

## Branches and the final cost comparison

The risk-curvature maximum argument uses the positivity of a comparison cosine on each short interval. A third minimizing action between accurate centers would contradict the sum of the two projected binary penalties in S1.3. The best-response order therefore gives exactly one switch for those pairs. Continuation beyond the exterior centers uses a replacement of the remaining half-line by the single action offset 8.20 followed by refitting. The saving comparison in `continuation.tex` lines 268–314 is a test of global optimality. The mass test can be applied to the smallest distant minimizing action at a switch, even if this action occurs only at a tie. It first gives the gap needed for the slope bound, then uses that slope to strengthen the next jump bound. With the stopping criterion at lines 389–407 the number of retained groups on each side can differ.

In `prices.tex` lines 51–84 the translation derivative has the correct sign for moving the outer half-line. It equals the integral in log posterior odds divided by the adjacent outer group mass. For the critical corner of the lower estimate in S5.1, direct substitution gives about 0.09284681344 at spacing 6.4 and log mass ratio 2.755. This exceeds the corner threshold 0.09284. The rank-two Hessian correction in lines 677–696 follows by differentiating the log mass ratio twice in cumulative probabilities. For the two masses the identity used there is twice the relative mass derivative times the derivative of the group's log ratio, plus the second derivative of that log ratio, equal to the squared first derivative. The signs are reversed together for the second orientation. The square bound using 5/8 and 4/5 has product 1/2 and leaves a positive semidefinite difference.

I checked the six cases of S5.5 independently by propagating the stated endpoint enclosures through the derivative, average and density estimates. The resulting upper bounds using the displayed rounded table entries are 0.974445, 0.975803, 0.832734, 0.970624, 0.986754 and 0.902666. All are below 0.99. `polynomials.py` checks the exact derivative polynomial in S4.1, the cross and diagonal sign calculations in S5.1 and both fourth-order allowances in S5.2.

The terminal group estimate in `prices.tex` lines 443–464 is valid. Reducing the density while keeping the group posterior fixed is legitimate because the harmonic weight increases in each argument. Relative to zero log odds the new normalized weight has increasing likelihood ratio in the observation. At zero log odds the even decreasing factor in the distance to the midpoint decreases both outer tails. The probability of a negative observation is bounded by the standard Gaussian survival at half the spacing. Pairing the transformed variable with its negative reduces the exponential moment inequality to comparing two hyperbolic cosines. Their arguments have absolute values proportional to the absolute difference between radius times spacing and log odds, and to the log odds itself. The first is at most the second by the stated hypothesis.

The receiver correction splits by sign. The last shared switch can pay the loss from insufficient terminal mass using the charged comparison for positive inner mean and the spacing slack at nonpositive inner mean. The stopping loss on each side is at most 0.78 millionths. This first gives 0.16690844. A spacing at most 6.4 would cost more than 15.231 millionths, exceeding the available excess over that bound. After excluding such spacings the extra short-spacing error vanishes. The five-pair argument in `prices.tex` lines 907–1022 accounts for missing fourth or fifth pairs out of the appropriate terminal surplus. It adds at least 2.266 + 0.349 − 0.004 + 0.34 + 0.017 = 2.968 millionths to the preliminary bound, giving 0.166911408.

I inspected the Chebyshev arithmetic, coefficient errors, sign tests, switch ranges, signed debits, terminal estimates and five-pair implementation in `checks/Appendix_E_guarantee.py`. I did not reimplement its complete polynomial calculation or independently check every auxiliary decimal inequality in the appendices. The independent tests are specific to the calculations described above. The verdict assumes correctness of the interval library, compiler and remaining analytic comparisons.

## Reproduction

Run from the directory containing the checks with Python 3.12 and python-flint 0.9.0. Keep assertions enabled. The C++ program uses signed 128-bit integer arithmetic for the numerator of each harmonic term.

```sh
python3 -B weighted.py
python3 -B curvature.py
python3 -B polynomials.py
clang++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all shortest.cpp -o shortest
python3 -B path_data.py | ./shortest
```

On the audit host the compiler also needed `-isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk`. An optional argument to `path_data.py` specifying the path to the original `current/checks/Path.py` adds an exact array comparison after generation.
