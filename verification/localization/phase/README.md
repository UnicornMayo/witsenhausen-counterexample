# From measured branches to the common displacement

The main result is in [Proof.md](Proof.md). [Completion.md](Completion.md) extracts the shorter proof for inserting the ninth group. Both apply to the original Gaussian source in G.1 of revision 3479729. The measured H63 inputs, L63 analytic correction bounds, fixed-trial tangent and analytic quadrature bounds and feasible policy are upstream hypotheses. No new estimate from a different revision is used.

The 61 measured updates, the nine-panel price chord and the fixed-trial comparison all pass. The transfer has strict slack above the completion charge of at least \(2.4105\cdot10^{-9}\) in the short case. I found no dependence on either later fourth-switch identification or the eleven-panel cost budget. The output is a bracket for that comparison, with both fourth endpoints still provisional. Establishing their departure, comparing all eleven or thirteen groups, stability under a shifted source and the final value conclusion are outside this audit.

## Replay

Use Python 3.12.16 with python-flint 0.9.0, assertions enabled, on a POSIX system. From this directory run

```sh
python3 -B Replay.py /absolute/path/to/the/original/manuscript
```

The tested tree is the unchanged localize/base snapshot of 3479729. Replay.py reads the two pinned manifests, stages the 176 core inputs and 16 additional files in a temporary directory inside this folder, and runs the checks in separate processes. The temporary directory is removed at completion. Neither the original files nor the stored logs are modified. The expected output is [Replay.log](Replay.log). The fixed trial receipt and ordinary reconstruction log match the distributed logs byte for byte on this machine. For the Phase.py receipt the replay ignores only its printed Python patch version line.

| Log | Computation and scope |
|---|---|
| [Entrance.log](Entrance.log) | The original entrance61.py checks Gaussian mass ratios, the slope and width interface, artificial ends and signed ray constants. |
| [Transfer.log](Transfer.log) | Transfer.py is an independent scalar check. It imports no project code. It decodes the authenticated two trial data files, checks reflection, lengths, reference gaps, trial bands, signed boundary speeds, both bracket margins, Gaussian mass tolerances, both completion proofs and the Young and chord charges. It also verifies the initial fourth-group odds and price from the unrestricted intervals. It uses exact fractions and Arb at 224 bits. |
| [BeforeBudget.log](BeforeBudget.log) | BeforeBudget.py runs the ordinary source through checks/two_boxes.py in memory after the published Phase.prepare replacement of the former weighted rank test. It checks the 61 updates, all physical action bands and mean discrepancies, long and short coverage, source moment caps and the central readouts. It removes the call to conditional, makes conditional and fourth_odds raise if called and permits prices(False) only. No later budget inputs can enter through those routines. |
| [PhaseReplay.log](PhaseReplay.log) | The original verification/Phase.py includes zero in its perturbation intervals. Its normal execution supplies a separate replay of the physical-to-phase comparison. The ordinary replay above is the test of the order of implications. |
| [Fixed.log](Fixed.log) | The original verification/central/Run.py runs Constants.py, Panels.py and Path.py. The least nine-panel pivot exceeds .0259987. This is the fixed-trial comparison. Matrices.py for another stability class is unnecessary. |
| [Nine.log](Nine.log) | Nine.py drives the original verification/methods/phase.py geometry, envelope and certify(9). It recomputes all 65 values, the quadrature and interpolation errors, and the strict concavity and chord tests. |

## Where the numerical assumptions enter

- The H63 starting geometry and the two endpoints are specified in verification/tex/L63/Reconstruction-section.tex. The short extension uses verification/methods/joincheck.py and the 22 passes in verification/entry/L63/physical/spacing26.py. On the subsequent two long wings checks/two_boxes.py widens the first right mean to 11.02, and the original first-center test is omitted. Only the initial short measurement uses the first right center above 7.50.
- In the same physical directory, spacing26.population retains the terminal sender force and separate additions to the pair multipliers, and measurements.adapt refines the two tail ratio bounds. source.force uses crossing26.bound with cap 4.19, below every censored distance. derivatives.deriv uses ray_deriv for the last incident pair and ray_own at a terminal group. entry.source verifies the variance caps on the last two labels below .005. On a short wing the penultimate group starts at or above 7.32 + 2.21 = 9.53 by the first mean and the next inward offset. The source variance caps for that row and the terminal row are .00428 and .003008.
- In checks/two_boxes.py, closer applies the nearer fixed point constraint. basis and wings fix the reference and linear projections. source_rows, prepare and compare_box implement the secant and projected residual inclusions. balance and store_traces use the moment equations directly. The reference for the physical comparison remains the same in the central interval. readouts and prices(False) precede the later conditional refinement.
- The .005 bracket in the historical last assertion of joincheck.completion is insufficient on its own for the current .006 bracket. The current checks/two_boxes.py bootstrap and Transfer.py both use the correct \((1.65-.006)^2>2.7\). The older allowance .0576 per tail mass in joincheck.completion dominates the .0544 proved in Completion.md. The original signed argument also passes. These distinctions do not change the comparison.
- The three auxiliary mass-coefficient evaluations in Transfer.py concern only scalar Gaussian inequalities. They supply no assumption about unidentified outer switches.

The paper and published verifiers were left unchanged. The four local Python files and six result logs plus Replay.log are audit materials. They impose no new file requirement on the paper.
