# Thirteen groups and the feasible cost

For the principal computation use [the proof guide](../Guide.md). This module checks that the trial inputs agree, then runs [fractions64.py](I67/fractions64.py) and [strict/upper67.py](strict/upper67.py). For the lower comparison Appendix F uses [Uniform.py](../methods/Uniform.py) and [phase.py](../methods/phase.py). The additional programs described below run in the extended check only.

The project driver runs [replay.py](replay.py) in `verification/price` with Python 3.12, python-flint 0.9.0, assertions enabled and an inherited open `WITS_SHARED_SLOT_FD`. The Unix driver passes this descriptor to each new Python process and stops on its first failure. All mathematical inputs are in the project. There are no network requests, input logs or host-specific launchers.

Read [Supplement I67](../../proof/I67/Thirteen.pdf) together with the retained comparison. The **lower** calculation assumes the physical measurements at a common phase for each minimizer. The **upper** calculation evaluates a specified policy on the whole source and has no such premise. Numerical reproduction leaves the analytic estimates and the reduction of every global minimizer to the measured groups to the proofs.

## Programs in the extended check

| Location | Programs in this module | What is checked |
|---|---|---|
| I67 §1 | [model67.py](I67/model67.py), [interface67.py](I67/interface67.py) | Exact rational change of coordinates at phase zero, velocity and reflection conventions, compatibility with the earlier trial, sufficient mass and action bounds, and the phase estimates before any exterior credit |
| I67 §2 | [fractions64.py](I67/fractions64.py) | Rational bounds in the separated-groups proof. The application uses .60 of within-group curvature from the .615 bound at the changed masses |
| I67 §3 | [matrix67.py](I67/matrix67.py) | All twelve cuts, the eight inner signed weights, the changed-mass odds, two chords on each panel, response bounds, dyadic rounding and integer leading minors. Reflection of the trial covers the other phase sign |
| I67 §4 | [cert67.py](I67/cert67.py) importing [price67.py](I67/price67.py) | Analytic and quadrature constants, twelve Chebyshev sites and a separate zero. The interpolated quantity is the restricted trial cost less both residual charges. The derivative is in the squared phase |
| I67 §5 | [upper67.py](I67/upper67.py) | Seventeen central panels at 46 nodes each and a half-step observation lattice of rate 80 through 88. Bounding the cost of using this report on the omitted panels and both rays encloses the full fitted cost |
| I67 §§1, 3, 5 | [strict/interface67.py](strict/interface67.py), [strict/matrix67.py](strict/matrix67.py), [strict/upper67.py](strict/upper67.py) | Additional runs with individual inequalities for the inner mass errors, centered terms, both panel endpoints and all sixteen neighboring upper-test margins |
| Retained domain | [independent.py](independent.py) | Cut tolerances, fifth and sixth mass errors, the endpoint and omitted-mass fraction, upper slope convention, and an alternative price evaluation |
| I67 §3 | [matrix_rebuild.py](matrix_rebuild.py) | An alternative assembly and determinant test on eight closed phase intervals covering both signs |

The seven I67 Python files, three JSON files and three strict programs reproduce their archived sources byte for byte. The three strict programs import the identical I67 model and data through the child process search path. The model and interface check the three input digests. The driver also requires exact agreement of [base.json](I67/data/base.json) and [motion.json](I67/data/motion.json) with the compact copies under `checks/proof/{I67,strict}/data`, and of [trial.json](I67/data/trial.json) with [the earlier trial](../../proof/Ordinary-lower/match/trial.json). It compares the shared Python sources too.

In the feasible policy the two `exterior` shifts are the values at the two outermost source cuts. The slope on each ray is replaced by twice ten to the minus eleven. The archived cost strings are unused. The allowance for evaluating the restricted fit on the omitted states is below 7.36 × 10⁻³⁹.

## Additional tests and shared assumptions

With the extended option [the project driver](../../checks/run.py) also runs [bridge.py](../../checks/bridge.py), [short.py](../../checks/short.py), [price.py](../../checks/price.py) and [whole.py](../../checks/whole.py). These include the exact two-panel transfer, all twelve direct pivots above .065634, exact arithmetic on the retained residual budget, a nine-site check and the 44-node, rate-76 upper with shift one third. The original matrix's integer pivot floor is .065633. These are distinct elimination tests. Neither number bounds a least eigenvalue.

The alternative matrix assembly uses the strict program's panel, chord, pair and centered enclosures. In physical mass units it forms the relative errors from differences of adjacent absolute rank errors, assembles dense outer products and intersects the two formulas for the common edge weight. After adding the signed square, it subtracts row radii, rounding down at scale 2^60 and charging one extra unit per entry for rounding the midpoint. It checks the 96 ratios of successive exact leading determinants against .06547.

The alternative numerical price uses only the decimal coefficient and velocity files. It evaluates the original Legendre polynomials at transformed zero-phase coordinates and the velocities at the new coordinates. It integrates the Legendre basis by its primitive recurrence and differentiates the translated Gaussian density with the report fixed. Writing the action as s and the observation as y, the integrand for the risk derivative apart from the constant 2s and the Gaussian factor is

    -2g(y) + (y-s) (g(y)^2 - 2s g(y)).

The rule has 41 source nodes on each panel, lattice (j+1/3)/56 through 65, ten interpolation sites and zero. It uses the source ellipse, refitting bounds, strip exclusion and phase majorant of I67 §4. For the changed derivative formula let c = 225² + 2·45·225 and e = .27. On each horizontal boundary the integrated absolute bound is (450 + c(1+e)) exp(e²/2), by the standard normal first absolute moment bound. The omitted lattice points are more than 19 units from the actions even after reserving one step. The two real tails are bounded by 2φ(19)(450/19 + c) using decreasing Gaussian integrands. The function `nodal_bound` combines these with the §4 source and refitting allowances before testing the interpolation. The resulting check shares the analytic bounds with I67. It provides a separate implementation of the finite sums.
