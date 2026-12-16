# Results and scope

[The article](main.pdf) studies a sender that moves a state to signal through a noisy observation. A receiver then estimates the moved state. Their joint cost includes both the movement and the estimation error.

## One measurement

Theorem 4.1 gives a criterion for reducing optimization over an ordered class to a scalar minimum. At a fixed reading the quadratic penalty on the difference of readings vanishes. Strict control of the remaining directions gives a unique minimizing profile at that reading. A separate estimate of the cost as a function of the reading is needed to choose among readings.

For the Gaussian application the reading is the sum of the probabilities to the left of four central switches, minus two. Equivalently, take the negative mean of the clipped label of the action. The latter formula applies to arbitrary action laws, including those of randomized senders.

## Three conclusions for the Gaussian source

Assume source variance 25, independent standard Gaussian noise and movement coefficient 1/25.

1. **Unrestricted value, Theorem 6.1.** The explicit sender $A$ and its full conditional mean satisfy
   $$
   0.16692231009554064768247581 < J_* \le J(A) < 0.166922310095540647682618268095951 .
   $$
   The endpoint difference is $1.42458095951 \times 10^{-22}$. The proof compares an unrestricted minimizer at its own displacement. Nine groups exclude a distant displacement. Eleven groups yield the required accuracy of the cuts. The final comparison on thirteen groups gives the lower endpoint. Only this last comparison is charged.
2. **Measured problem, Theorem 6.5.** On the specified bounded interval the receiver is fitted again using only that population. In the localized class the minimizing profile is unique at each attainable reading. The overall minimizer there is odd. This conclusion uses [an additional comparison between arbitrary profiles](verification/central/Class.pdf).
3. **Recovery on the line, Theorem 6.6.** At the upper cost ceiling the action law selects a trial. The mean absolute errors of the two realized decisions, using the same state and noise, are below $6.05\times10^{-9}$ and $9.67\times10^{-9}$ respectively. Corollary 6.7 allows any admissible profile at the same reading whose cost on the retained interval is at most the trial cost. After extension by $A$, its respective errors are below $6.07\times10^{-9}$ and $10^{-8}$. This includes the constrained minimizer. The [selected-policy argument](Supported.pdf) keeps the original Gaussian ranks. Its budget above the lower endpoint leaves a residual floor if the optimum exceeds that endpoint.

The value certificate is computer-assisted. It leaves open exact optimality of the explicit sender and uniqueness on the whole line. Consult the [guide](verification/Guide.md) for hypotheses and the [record](verification/Results.md) for arithmetic checks. The [additional research notes](extensions/README.md) supply no input to these conclusions.
