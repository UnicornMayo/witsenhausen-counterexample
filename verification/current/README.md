# Optimal Transport, Signaling Structure and Global Bounds for Witsenhausen’s Counterexample

[Main paper](main.pdf) · [Supplementary material](supplement.pdf) · [Expected numerical output](Verification.txt)

The main paper develops the analytical arguments and applies them to Witsenhausen’s counterexample. The separate supplement gives the policy formula and technical estimates specific to the original parameters. Theorem A is computer-assisted. Terminology.md records the notation used in both documents.

For initial-state variance 25, unit observation noise variance and control-cost weight 1/25, the result is

    0.166911408 ≤ J_* ≤ J(A,g_A) < 0.166922310095540648.

## Reading the proof

1. Sections 1 and 2 formulate the control problem using optimal transport and derive the overlap penalty for a common estimator.
2. Sections 3–5 analyze switches, establish the Bellman comparison and reduce a local comparison to scalar inequalities.
3. Section 6 constructs a feasible policy and proves the bounds at Witsenhausen’s original parameters. Appendices A–C derive the finite Bellman comparison. Appendix D establishes the branch estimates. Appendix E bounds the costs along consecutive branches.
4. Appendix F collects the Gaussian mixture identities for refitting, differentiation of posterior averages and the Gaussian overlap kernel and its derivatives. Sections 2 and 3 and Appendix E use these results.

References beginning with S point to the separate supplement. Its first page links to the calculations for each argument in the paper.

| Supplement | Subject | Main paper |
| --- | --- | --- |
| S1 | Gaussian risk bounds and exclusion of an intermediate action | Section 4 and Appendices B and D |
| S2 | Feasible policy and integration errors | Section 6.1 |
| S3 | Local costs, rounding, path minima and spacing | Sections 6.2–6.5 and Appendices A–C |
| S4 | Risk derivatives, switches and conditional moments | Appendix D |
| S5 | Refitting, adjacent groups and exterior half-lines | Appendix E |

## Building the two documents

Use main.tex as the main document in Overleaf. To compile the supplement separately, select supplement.tex. Each root builds from the source files in sections/ without the other PDF or its build files. Both use 10-point type on A4 paper with 24 mm margins.

    tectonic main.tex
    tectonic supplement.tex

The commands above work in either order. Internal links stay within each PDF. References to the other document use the printed numbers in sections/companion-numbers.tex. After renumbering a cited result, run the following commands from the project root to refresh these numbers and rebuild both PDFs.

    python3 refresh-references.py
    tectonic main.tex
    tectonic supplement.tex

Use python3 refresh-references.py --check to verify the numbers without changing the sources.

## Checking the numerical results

Use Python 3.12 with assertions enabled and python-flint 0.9.0. The programs generate their inputs in memory. Set PYTHON to the path of the interpreter if needed.

    python3 -m pip install python-flint==0.9.0
    sh checks/run.sh > replay.txt
    cmp Verification.txt replay.txt

* Upper.py gives the integer data of the 19 polynomial pieces and two affine tails in Section S2. It bounds the full cost by 0.166922310095540647682618268095951. Theorem A rounds this upper bound outward.
* Path.py computes the Bellman minima and verifies the spacing estimates in Appendix C and Section S3.
* Appendix_E_guarantee.py checks the comparison of two neighboring groups in Section S5.6. It bounds continuous ranges of the inner mean and the spacing using Chebyshev polynomials with rigorous error bounds. It also verifies terminal inequalities and the estimates for the first five pairs in Section E.7. Curvature is proved analytically.

In Section 6.5 the comparison starts at 0.16691 and loses at most 0.00000078 at each end. This gives the intermediate lower bound 0.16690844. The spacing theorem in Section E.7 retains at least 0.000002968 from up to five pairs and two terminal surpluses, giving 0.166911408. The Gaussian-weighted root mean square spacing error is below 0.039. These deductions use the analytic comparisons in addition to the numerical checks.

The programs retain their output labels for reproducibility. In the transcript, “Movement” denotes control cost, “Source” refers to the initial-state distribution and “prices” refers to lower bounds on costs.
