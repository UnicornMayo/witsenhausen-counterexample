# Signaling Structure and Scalar Reduction in Witsenhausen’s Counterexample

**Research draft, 15 December 2026.** [Read the article](main.pdf) or see the [results and limitations](Results.md).

## Reading the paper

How much does near-optimal cost tell us about the decisions of both controllers? The paper follows a single statistic from ordered policies to the action law of an arbitrary sender.

* **Sections 1–3** derive the cost of sharing an estimator and the equations for moving signals and switching thresholds. These equations locate the groups used in the comparison.
* **Sections 4–5** give the scalar reduction. When a quadratic penalty in one statistic yields strict convexity, comparing policies at equal displacement eliminates the penalty. A label on actions determines the statistic even when switches cannot be identified.
* **Section 6** applies the argument to Witsenhausen’s Gaussian example. The same four central switching thresholds determine the displacement throughout. Theorem 6.1 concerns the unrestricted value. Theorem 6.5 establishes uniqueness within a localized class on a bounded interval with its own MMSE estimator. Theorem 6.6 and Corollary 6.7 compare controllers at the same state and noise on the whole line.

Appendices A–D develop the general estimates. Appendix E uses the first part of each fifth branch to locate the switch into the sixth branch and bound its length from below. Appendix F shows why matching four central ranks controls the one negative direction of the quadratic lower estimate and bounds the corrected trial costs. Appendix G separates the numerical inputs to the unrestricted value, recovery on the line and uniqueness on the retained interval.

## Manuscript

Use [main.tex](main.tex) as the root file. The proof has three sets of supporting documents.

| Question | Where to look |
|---|---|
| How does an unrestricted minimizer enter the restricted class? | [Entry](Entry.pdf) and [Localization](Localization.pdf) give the local estimates for Appendix E. |
| Why is comparison at a matched trial sufficient for the value? | [Gaussian estimates](verification/central/Gaussian.pdf) give the matrix bounds for F.1–F.2 and the quadrature errors for the corrected trial cost in F.3. |
| How much does the reading tell us about the two controllers? | [Recovery](Supported.pdf) and the residual in [Scalar](Scalar.pdf) give the whole-line bounds for the trial and for every qualifying profile on its slice. |
| What else gives uniqueness and growth on the interval? | [Class comparison](verification/central/Class.pdf), [Stability](Stability.pdf) and [Scalar growth](Scalar.pdf) control chords between arbitrary profiles and the remaining direction. |

See the [proof guide](verification/Guide.md) for exact dependencies and corrections. The [research extensions](extensions/README.md) are independent of the article.

Run LaTeX twice with cross-references or use Tectonic. The principal documents can be built individually from the project root.

```sh
tectonic main.tex
tectonic Entry.tex
tectonic Localization.tex
tectonic verification/central/Gaussian.tex
tectonic verification/central/Class.tex
tectonic Supported.tex
tectonic Stability.tex
tectonic Scalar.tex
```

The [early comparison](proof/Ordinary-lower/H63/Early.pdf) uses the root wrapper [Early.tex](Early.tex). The [compact calculations](verification/Compact.pdf) have their own [source](verification/Compact.tex). Source and PDF files in the extensions directory are independent of these builds. No shell escape or solver execution is needed for typesetting.

## Checking the arithmetic

Use a POSIX host, Python 3.12 and a C++17 compiler supporting the undefined-behavior sanitizer. The runs use assertions. The driver checks and copies its pinned inputs before performing the arithmetic. Do not set Python optimization.

```sh
shasum -a 256 -c verification/manifest.sha256
shasum -a 256 -c verification/additional.sha256
python3 -m venv .venv
.venv/bin/python3 -m pip install -r requirements.txt
.venv/bin/python3 -B checks/run.py --value
.venv/bin/python3 -B verification/Phase.py .
.venv/bin/python3 -B verification/continuation/Continue.py
.venv/bin/python3 -B verification/central/Run.py
.venv/bin/python3 -B checks/run.py --shifted
.venv/bin/python3 -B verification/Applications.py
.venv/bin/python3 -B verification/Matrices.py .
```

These seven commands cover the numerical inputs to the article. The following list explains how they enter Appendix G. Some commands supply more than one conclusion.

* **G.1.** The value driver checks the feasible cost, ordering, local estimates and corrected prices. [Phase.py](verification/Phase.py) uses one reconstruction for both sources. [Continue.py](verification/continuation/Continue.py) gives the switch comparisons. [Run.py](verification/central/Run.py) checks four matrices for the three trial families. The contact estimates in [Applications.py](verification/Applications.py) also enter the value argument.
* **G.2.** The shifted driver checks the additional selection estimates. The speed and density bounds in [Matrices.py](verification/Matrices.py) and the recovery calculations in Applications.py give the errors on the whole line. The residual and membership checks run inside the value driver using the same eight thirteen-panel samples.
* **G.3.** Matrices.py also checks the separate curvature estimate throughout the measured class. [Scalar §2](Scalar.pdf) derives the estimates along the trial by centered differences with analytic error bounds. The earlier tangent program is optional.

The [replay record](verification/Results.md) links transcripts and explains the extended and independent checks. For the optional arithmetic audits run the following from this directory.

```sh
.venv/bin/python3 -B audit/replay.py
.venv/bin/python3 -B audit/LabelAudit.py .
.venv/bin/python3 -B audit/DescentAudit.py
.venv/bin/python3 -B extensions/Obstruction.py
```

Checksums describe the files as distributed. Recompilation can change PDF metadata even when the text is unchanged. The numerical manifest is independent of the typeset files.
