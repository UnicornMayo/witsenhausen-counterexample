# Additional research notes

These notes are outside the value proof. Their results have received targeted review. They require independent refereeing before publication. Compile each source in this directory with Tectonic.

* [An asymmetric source with unrestricted actions](Example.pdf) applies the branch theorem of Section 3 to a three-component source. The arithmetic is in [Applications.py](../verification/Applications.py).
* [Sharp constants for the binary switch comparison](Switch.pdf) identifies the largest rate of growth of the log odds compatible with simultaneous decrease of loss, force and price in Appendix D.3. It includes a residual bound for a fixed receiver and fixed corrections and proves the sharp bound $-E_d/F\le3/4$.
* [Certifying a scalar interval](Grid.md) improves the interpolation bound by retaining variation between approximate profiles. No extra inner optimization is needed.
* [Both controllers under repeated responses](Rounds.pdf) proves the sharp rates for the change of decisions in every finite dimension. Uniform approach to the set of mutual responses has no rate here. The last example shows why this set can include much more expensive policies.
* [Reading a signaling policy from imperfect measurements](Readings.pdf) prices errors in the measured locations of jumps. It allows the measured conditional laws to have atoms, including mass at the classification threshold. The numerical constants in the application are those of Proposition 2.6 of [the stability proof](../Supported.pdf).
* [Why the scalar bounds do not suffice](Obstruction.pdf) constructs two analytic functions satisfying the scalar Gaussian curvature comparisons. At the first Appendix E contact threshold the second example even obeys both derivative estimates, yet violates the mixed risk and slope comparison. These functions are not attainable Gaussian risk profiles. They give no counterexample to the control theorem. The [rational calculations](Obstruction.py) have a [recorded run](Obstruction.txt).
* [Choosing a comparison](Choice.pdf) proves that for fixed scalar risk data the best normalized signed test is unique. For each of the four contact rows in E.2.1, a polynomial choice of signed coefficients and a polynomial trial suffice throughout the full displacement range after an elementary exclusion through .20. A finite search is guaranteed to succeed. The theorem does not bound its cost or replace the explicit inequalities actually used.
* [Gaussian stability for vector actions](Vector.pdf) extends the supporting-slope estimate to vector actions. It gives a sharp result through dimension five and for separable potentials in any dimension. No claim about general sharpness in higher dimension is needed here.
* [Sensitivity of a Gaussian conditional mean](Posterior.pdf) starts with §10 of [the analytical companion](../Stability.pdf), then studies the second term in the three moduli. The term for changing the fit at fixed observations differs from the term for changing observations with one fit. This refinement is separate from the affinity estimate used to compare the control policies.

[Back to the research summary](../Results.md)

