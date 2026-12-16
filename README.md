# The optimality gap in Witsenhausen’s counterexample

[Why the bound is this precise](verification/PRECISION.md) · [Run the checks](#run-the-checks) · [Proof dependencies](verification/localization/README.md) · [Audit record](verification/VERIFICATION.md)

This repository bounds the difference between the cost of an explicit nineteen-panel sender with its fitted estimator and the minimum over all admissible policies. For independent $X\sim N(0,25)$ and $Z\sim N(0,1)$, the sender chooses $V=S(X)$ and the receiver observes $Y=V+Z$. The objective is

$$
J(S,g) = 0.04\,\mathbb{E}[(V-X)^2] + \mathbb{E}[(V-g(Y))^2].
$$

Let $J_*$ denote the minimum and $J(A,g_A)$ the cost of the specified sender with its fitted estimator. Under the analytic estimates and numerical enclosures documented below, the comparison gives

```text
0.166922310095540647682618176  <  J_*  ≤  J(A,g_A)  <  0.166922310095540647682618268095951
```

The decimal endpoints differ by **9.2095951 × 10⁻²⁶**. This bounds how much any policy could improve on the specified policy. It leaves open whether the policy is optimal or unique.

## Why the gap is small

First, the occupation and reconstruction arguments show that every minimizing sender has thirteen occupied groups on the central interval $[-48.78,48.78]$. The cost comparison on that interval keeps the original Gaussian mass and refits the receiver. It also retains positive terms for discrepancies in group actions and switches.

A first estimate of the cost outside the interval tightens the admissible switches and group means. The second estimate uses these tighter bounds. Only the second contribution enters the final lower bound. The [precision note](verification/PRECISION.md) gives the exact integer subtraction and explains why the earlier switch tolerances do not set the precision of the final cost.

## Run the checks

From the repository root, the integrity check uses only Python’s standard library.

```sh
python3.12 -B verification/verify.py integrity
```

The numerical replay uses Python 3.12 and python-flint 0.9.0. The full run also requires a POSIX environment and a C++17 compiler with signed 128-bit integers and the undefined-behavior sanitizer. Keep Python assertions enabled. No TeX installation is needed.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r verification/requirements.txt
python -B verification/verify.py full
```

For a shorter check, replace `full` with `localization` for the occupation and reconstruction calculations, `tails` for the exterior calculation, or `alternate` for its second integral representation. Each partial run assumes the other steps. See [all verification routes and platform notes](verification/README.md#reproduce) and [the independent checks](verification/independent/checks/README.md).

## Where to find each argument

| Question | Proof and numerical evidence |
|---|---|
| How is the feasible cost bounded? | [Nineteen-panel sender and integration](verification/current/checks/Upper.py) and [supplement, Section S2](verification/current/supplement.pdf) |
| Why do low-risk components receive positive mass? | [Occupation argument](verification/localization/H63/H63.md) and [corrected estimates](verification/localization/H63/STATUS.md) |
| How are the two sides reconstructed without assuming symmetry? | [Reconstruction](verification/localization/Joint.md), [192-bit run](verification/localization/Joint192.log) and [256-bit run](verification/localization/Joint256.log) |
| Why does the restricted comparison apply to an unrestricted minimizer? | [Localization proof](verification/Localization.pdf), [implication order](verification/localization/README.md) and [transition checks](verification/localization/Transition.log) |
| Which estimates enter the central cost? | [Retained manuscript](verification/retained/main.pdf), [required corrections](verification/retained/proof/Addenda.pdf) and [verification guide](verification/retained/verification/Guide.md) |
| How are the tails bounded? | [Exterior proof](verification/Proof.pdf), [switch and moment estimates](verification/Residual.py) and [two integral calculations](verification/Rays.py) |
| What was independently reviewed? | [Initial report](verification/independent/Witsenhausen-Audit.pdf) and [subsequent verification record](verification/VERIFICATION.md) |

## Scope and reproducibility

This is a computer-assisted argument for review. The numerical checks establish inequalities given their mathematical hypotheses. The review did not independently rederive every receiver and interpolation estimate. No proof assistant has verified the full argument. The [shorter manuscript](verification/current/main.pdf) gives a separate lower bound of 0.166911408. Its improvements are not added to the high-precision comparison.

The [verification directory](verification/) preserves the checked package, including the original filenames, proof documents and recorded logs. Some supporting arguments are available only as PDFs. The [checksum manifest](verification/SHA256SUMS) covers these documents along with the programs and data. Removing or rebuilding them in place changes the verified snapshot. All historical paths in the accompanying notes are relative to that directory unless the note specifies a subdirectory.
