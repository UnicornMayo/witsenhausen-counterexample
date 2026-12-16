# Witsenhausen’s counterexample — a computer-assisted value comparison

[Localization proof](Localization.pdf) · [Exterior proof](Proof.pdf) · [Why the precision is possible](PRECISION.md) · [Audit map](localization/README.md) · [Original independent report](independent/Witsenhausen-Audit.pdf)

**Research release for review, 16 December 2026.** For initial variance 25, observation noise variance 1 and control coefficient 0.04, the proposed interval for the unrestricted minimum is

```text
0.166922310095540647682618176        < J_*
                                     ≤ J(A,g_A)
                                     < 0.166922310095540647682618268095951
```

The difference of these decimal endpoints is **9.2095951 × 10⁻²⁶**. The upper endpoint uses an explicit nineteen-panel sender with two exterior affine rays and its fitted estimator. It is independent of the lower-bound argument. The lower endpoint uses the full mathematical argument in the retained manuscript with corrections, the localization audit and the two-pass exterior comparison.

**Scope.** The H63 occupation and L63 reconstruction arguments have been checked together for the original Gaussian source. The measured groups are derived for an arbitrary attained optimum without assuming an odd policy. This is a computer-assisted research argument, conditional on the cited analytic estimates and correct interval enclosures. No proof assistant has checked it. In particular the independent audit does not recreate every analytic estimate of the retained receiver comparison. No claim of a unique optimal policy is needed.

## Reading order

1. Start with [the precision explanation](PRECISION.md). The purpose of localization is to license a cost inequality. The localization tolerances themselves need no 25-digit accuracy.
2. Use the archived [article](retained/main.pdf) and [verification guide](retained/verification/Guide.md), including [the corrections](retained/proof/Addenda.pdf). The original 346-file tree is preserved. Read the [new ten-page proof](Localization.pdf) and [dependency map](localization/README.md) for the order of implications, including the replacement of the old occupation charge, the seven initial short-wing inequalities, the temporary eleven-panel continuation and the final restriction at original mass.
3. Use [the exterior proof](Proof.pdf) for the passage beyond the last retained switches. It records the two signs of the estimator correction and the two reserved squared mean errors explicitly. The lower endpoint is rounded down only at the last step.
4. Read [the first independent report](independent/Witsenhausen-Audit.pdf) alongside [the later H63 review](localization/H63/STATUS.md), [the L63 reconstruction](localization/Joint.md) and [the subsequent arithmetic checks](localization/Transition.log). The first report predates this localization work. Its optional tighter numerical endpoint is outside the headline claim.
5. The [shorter manuscript variant](current/main.pdf) and its [supplement](current/supplement.pdf) establish a separate 0.166911408 route using three verifiers.

## Choose a level of verification

| Route | What it establishes, given the corresponding analytic arguments |
|---|---|
| `current` | A separate strengthening of the present paper to **0.166911408**. Its proof uses up to five consecutive pairs, the extra central contribution and sharper terminal costs. It needs three Python verifiers. It includes no archived localization step. |
| `retained` | The archived unrestricted value argument at commit `3479729acb33b5f08cab4e34f08cf5ed28d2542d`. It bounds the refitted cost at the original mass on [−48.78, 48.78] below by 0.16692231009554064768247581, with additional squared errors. |
| `tails` | The new exterior calculation conditional on the archived retained comparison. It uses the current Gaussian heat expansion and complex interval integration. |
| `alternate` | The same mathematical comparison with a finite exponential sum, Gaussian survival probabilities and real Taylor quadrature. Both runs use the same interval library. |
| `localization` | Recomputes the H63 and L63 audit checks, both new joint runs, the pre-budget comparison, and additional scalar and corner tests. |
| `full` | Runs the five routes and the three additional exterior diagnostics. The new lower bound uses the retained estimate and its exterior extension. **Do not add the current paper's surplus to this estimate.** |

The sharp extension is proved in [Proof.pdf](Proof.pdf). The separate manuscript in [current/](current/README.md) keeps the shorter route available. Its three checks and the two new scripts are small compared with the historical work required to prove entry into the thirteen-group comparison. The 176 computational inputs in the [archived manifest](retained/verification/manifest.sha256) remain part of the unrestricted high-precision argument.

## Reproduce

Use Python 3.12, python-flint 0.9.0 and assertions enabled. A POSIX host and a C++17 compiler with signed 128-bit integers and the undefined-behavior sanitizer are required for the complete route. The exterior calculation needs only Python and python-flint. All mathematical inputs are local. Start in the extracted package root with unchanged line endings. Use an external virtual environment.

```sh
python3.12 -m venv ../wits-env
. ../wits-env/bin/activate
python3 -m pip install -r requirements.txt
python3 -B verify.py integrity
python3 -B verify.py full
```

For the new checks alone use `python3 -B verify.py localization`. This includes the pre-budget audit and both 192-bit and 256-bit runs of the second joint solver. The `tails` and `alternate` routes each include the measurement calculation. Partial routes assume the other mathematical inputs. The driver checks all release digests and both archived manifests, and stops at the first failed assertion. Run only from a trusted local extraction.

For the additional independent audit, choose a new output directory outside the package. This is a separate calculation, including the independent all-edge graph traversal.

```sh
python3 -B independent/checks/run.py "$PWD" ../wits-independent-results
```

The test system used Python 3.12.16 with Clang and the macOS 26.5 SDK. On that host the default 27.0 SDK produced a linker error in the independent graph build. If using the same installation set `export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk` before the checks. The algorithm has no dependency on that specific SDK.

To rebuild the two new notes use `tectonic Localization.tex` and `tectonic Proof.tex` in this folder. TeX is unnecessary for running the verifiers.

## Where the improvement comes from

The retained proof pays for discrepancies in switch probabilities and conditional actions. Projecting onto the conditional mean of the sixth group separates one charge from the other positive terms. The rest controls the input ranges for the new calculation. On each side it suffices to consider a single unknown threshold beyond which actions are far from the sixth mean.

1. Near that mean, keeping the fifth group in the full estimator gives a quadratic risk bound from two tangents.
2. Beyond the threshold, allocate the positive part of the estimator correction on the right and the negative part on the left. Concavity in the allocated weight gives affine lower bounds in the action. The assigned weights integrate to at most one on each side.
3. Add the reserved squared mean discrepancy once. The first pass bounds the remaining errors below 2 × 10⁻²⁵ in total. Recompute the measurements, then replace the first contribution by the second. The sharper pass covers 2,601 threshold cases and 33 intervals for the sixth mean. All points between endpoints and the entire last half-line are covered analytically.

## Audit trail

- [Current replay](logs/Central.log) and [three source programs](current/checks/). The feasible policy and the path computation are unchanged from the nineteen-panel draft. The change in the lower bound comes from Appendix E.
- [Archived value replay](logs/v13.log), [phase](logs/Phase.py.log), [continuation](logs/Continue.py.log), [central matrices](logs/Run.py.log) and [applications](logs/Applications.py.log). These cover the five commands for Appendix G.1. See the [archived guide](retained/verification/Guide.md) and [required corrections](retained/proof/Addenda.pdf). The separate uniqueness and recovery targets were outside this test.
- [Measurements](logs/Residual.log), [heat replay](logs/Rays.log), [Gaussian-tail replay](logs/Alternate.log). The two final unrounded upper estimates for the remaining gap are each below 9.171 × 10⁻²⁶. Both imply the same displayed decimal endpoints.
- The additional diagnostics in [audit/](audit/) can each be run from the root with the same Python and `-B`. [KappaAudit.py](audit/KappaAudit.py) checks all 3,252 allocation partitions and odds coverage. [NearAudit.py](audit/NearAudit.py) compares all 66 interval formulas against a separate Gauss–Legendre calculation. [Witness.py](audit/Witness.py) independently recombines the weakest two cells using the same coefficient routines. These diagnostics supplement the two principal replays.
- [SHA256SUMS](SHA256SUMS) pins all release files except the digest list itself. It checks consistency. It provides no authentication of the analytic claims.

## What changed in this release

The archived mathematical inputs, feasible sender, current manuscript, two exterior programs and original logs are unchanged. Added material covers the unrestricted-to-retained argument, a second reconstruction at two precisions, the original independent report and its local checks. The two explanatory notes and runner have been updated. The audit’s historical replay log uses a generic interpreter name in place of a local path. Its nested digest list reflects that documentation change. See [the verification record](VERIFICATION.md) for exact test scope.

The historical nine-group, eleven-group and eight-rank thirteen-group drafts are separate comparison material. The retained argument uses its own nine-, eleven- and thirteen-panel trials in sequence, with four central ranks. No alternative historical tail calculation is required.
