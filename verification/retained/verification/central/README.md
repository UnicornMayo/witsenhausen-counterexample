# Gaussian comparisons for Appendix F

The fixed-trial argument is in [Appendix F](../../sections/certificates.tex) and [Gaussian estimates for the measured comparison](Gaussian.pdf). Sections 1–4 of the supplement supply the trial concentration and receiver inequalities. Section 5 explains how the interpolation remainders cover every phase, including both ends of each signed interval. Section 6 bounds the quadrature errors used in Appendix F.3.

From the project root, with Python 3 and python-flint 0.9.0, run

~~~sh
python3 -B verification/central/Run.py
~~~

Leave assertions enabled. [Receipt.txt](Receipt.txt) records a successful run. No external file or service is needed.

| Source | Role |
|---|---|
| [Constants.py](Constants.py) | Bounds used in the transport and receiver square completions |
| [Panels.py](Panels.py) | Gaussian length, slope, band, gap and crossing inequalities |
| [Bridge.py](Bridge.py), [Bounds.py](Bounds.py), [Forms.py](Forms.py) | Checked trial inputs, degree-five interpolation with remainder and the coefficients of adjacent pairs |
| [Path.py](Path.py) | Three matrices for nine groups, one common lower matrix for eleven and thirteen groups, and the unpenalized negative directions |

For eleven groups extend the vectors by zero on the two omitted cuts and the two omitted end groups. Each extra pair in the thirteen-group form costs at most $.002 z_i^2$ on the adjacent retained group. Deduct these two terms before the pivot test. The resulting lower matrix has least pivot above .0233. Its restriction proves the eleven-group case. Reflection covers both signs of the displacement. The phase limits are 3.38 for nine groups and .060 for eleven and thirteen groups. [Center.py](Center.py) and the former elimination routines are retained for reference. The separate thirteen-group price bound in Appendix F.3 uses 0.000247. The comparison at any of these trials starts at that specified trial. To compare arbitrary pairs in the localized measured class, follow [Stability](../../Stability.pdf), [the supporting calculations](Class.pdf) and [Matrices.py](../Matrices.py). The value, localization and scalar price use the other checks in Appendix G.
