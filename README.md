# Witsenhausen’s counterexample

[Supplementary PDF](supplement/supplement.pdf) · [Lean proofs](lean/README.md) · [Numerical checks](checks/Supplement.py) · [Verification reports](reports/README.md)

This repository accompanies *Optimal Transport, Signaling Structure and Global Bounds for Witsenhausen’s Counterexample*. It also contains a separate computer-assisted analysis of the optimality gap for an explicit nineteen-panel sender.

For independent $X\sim N(0,25)$ and $Z\sim N(0,1)$, the sender chooses $V=S(X)$ and the receiver observes $Y=V+Z$. The objective is

$$
J(S,g) = 0.04\,\mathbb{E}[(V-X)^2] + \mathbb{E}[(V-g(Y))^2].
$$

## Which bound does each argument establish?

| Result | Evidence and assumptions |
| --- | --- |
| Lower bound $0.1669091$ | [Lean](lean/guide/Main.md) proves this bound for every measurable minimizing pair. The transfer to all policies assumes classical attainment. |
| Feasible cost below $0.166922310095540648$ | [Supplement S2](supplement/supplement.pdf) defines the sender. The [numerical verifier](checks/Supplement.py) checks the upper estimate using exact arithmetic and rigorous intervals. |
| Optimality gap below $9.21 \times 10^{-26}$ | The [refined comparison](#refined-optimality-gap) uses additional analytic estimates and numerical enclosures. The Lean package does not certify this sharper lower bound. |

The classical existence theorem and the numerical feasible-policy certificate remain external to Lean. The [assumption map](lean/guide/Assumptions.md) specifies which conclusions use a comparison policy, including joint stability, optimal-sender structure and the strict density-weighted RMS bound below 0.040.

## Run the checks

Run commands from the repository root. Each verification path can be run independently.

### Supplement S1–S5

Use Python 3.12 with assertions enabled. The [requirements file](verification/requirements.txt) pins the only numerical dependency, python-flint 0.9.0.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r verification/requirements.txt
python -B checks/Supplement.py > replay.txt
cmp Verification.txt replay.txt
```

The [expected output](Verification.txt) includes the feasible-policy estimate, Bellman calculations, adjacent-group comparison and final lower bound. For the policy alone run `python -B checks/Supplement.py S2`. Use `--details` for intermediate comparisons.

The [32-page PDF](supplement/supplement.pdf) and its [LaTeX source](supplement/supplement.tex) are in `supplement/`. To build a separate copy with Tectonic, run

```sh
mkdir -p build/supplement
tectonic --outdir build/supplement supplement/supplement.tex
```

### Lean proofs

The [Lean package](lean/README.md) covers the 25 numbered main results, Algorithm 1 and Appendices A–F. The [primary import](lean/src/WitsenhausenCore.lean) includes the generalizations and revision proofs. The [complete import](lean/optional/WitsenhausenComplete.lean) adds independent checks.

Use Lean 4.34.0-rc1 and the [pinned Mathlib checkout](lean/reports/Toolchain.txt). Set `LEAN_BIN` to the directory containing the Lean executable and `LEAN_PACKAGES` to the Lake packages directory containing the built `mathlib` checkout and its dependencies. See the [build instructions](lean/README.md#reproduce-the-checks).

```sh
sh lean/recheck.sh --full
```

Omit `--full` to run only the 1,395 primary modules. Both modes build into a fresh directory and check the kernel replay, theorem dependencies and public interfaces. The [verification summary](reports/Witsenhausen-Reduced-Verification.txt) records the results of the complete run.

### Refined comparison

Check the integrity of the original research package with the Python standard library. The full numerical run uses the Python environment above, a POSIX system and a C++17 compiler supporting signed 128-bit integers and the undefined-behavior sanitizer.

```sh
python3.12 -B verification/verify.py integrity
python -B verification/verify.py full
```

For a partial run, replace `full` with `localization`, `tails` or `alternate`. Each partial run assumes the other steps. See the [verification guide](verification/README.md#reproduce), [independent checks](verification/independent/checks/README.md) and [audit record](verification/VERIFICATION.md).

## Refined optimality gap

Let $J_*$ denote the minimum and $J(A,g_A)$ the cost of the specified sender with its fitted estimator. Under the analytic estimates and numerical enclosures documented below, the comparison gives

```text
0.166922310095540647682618176  <  J_*  ≤  J(A,g_A)  <  0.166922310095540647682618268095951
```

The decimal endpoints differ by **9.2095951 × 10⁻²⁶**. This bounds how much any policy could improve on the specified policy. It leaves open whether the policy is optimal or unique.

### Why the gap is small

First, the occupation and reconstruction arguments show that every minimizing sender has thirteen occupied groups on the central interval $[-48.78,48.78]$. The cost comparison on that interval keeps the original Gaussian mass and refits the receiver. It also retains positive terms for discrepancies in group actions and switches.

A first estimate of the cost outside the interval tightens the admissible switches and group means. The second estimate uses these tighter bounds. Only the second contribution enters the final lower bound. The [precision note](verification/PRECISION.md) gives the exact integer subtraction and explains why the earlier switch tolerances do not set the precision of the final cost.

### Where to find each argument

| Question | Proof and numerical evidence |
|---|---|
| How is the feasible cost bounded? | [Nineteen-panel sender and integration](verification/current/checks/Upper.py) and [supplement, Section S2](verification/current/supplement.pdf) |
| Why do low-risk components receive positive mass? | [Occupation argument](verification/localization/H63/H63.md) and [corrected estimates](verification/localization/H63/STATUS.md) |
| How are the two sides reconstructed without assuming symmetry? | [Reconstruction](verification/localization/Joint.md), [192-bit run](verification/localization/Joint192.log) and [256-bit run](verification/localization/Joint256.log) |
| Why does the restricted comparison apply to an unrestricted minimizer? | [Localization proof](verification/Localization.pdf), [implication order](verification/localization/README.md) and [transition checks](verification/localization/Transition.log) |
| Which estimates enter the central cost? | [Retained manuscript](verification/retained/main.pdf), [required corrections](verification/retained/proof/Addenda.pdf) and [verification guide](verification/retained/verification/Guide.md) |
| How are the tails bounded? | [Exterior proof](verification/Proof.pdf), [switch and moment estimates](verification/Residual.py) and [two integral calculations](verification/Rays.py) |
| What was independently reviewed? | [Initial report](verification/independent/Witsenhausen-Audit.pdf) and [subsequent verification record](verification/VERIFICATION.md) |

## Versions and scope

The Lean statement map uses manuscript revision `fd003a2`. The supplement comes from `0b45a45`, which revised the exposition in S1–S5 and left the main paper, numerical program and expected output unchanged. See [source revisions and checksums](reports/README.md).

The refined comparison is a computer-assisted argument for review. Its numerical checks establish inequalities given their mathematical hypotheses. The independent review did not rederive every receiver and interpolation estimate. The [earlier manuscript](verification/current/main.pdf) in the archived package gives a separate lower bound of 0.166911408. Its improvements are not added to the high-precision comparison.

The [verification directory](verification/) preserves the checked package, including the original filenames, proof documents and recorded logs. Some supporting arguments are available only as PDFs. The [checksum manifest](verification/SHA256SUMS) covers these documents along with the programs and data. Removing or rebuilding them in place changes the verified snapshot. All historical paths in the accompanying notes are relative to that directory unless the note specifies a subdirectory.
