# Verification record

This release concerns the Gaussian value problem with initial variance 25, observation noise variance 1 and control coefficient .04. It is a mathematical research package. Reproducing numerical inequalities and proving their applicability to an arbitrary minimizer are distinct tasks.

## What was checked on 16 December 2026

- The frozen retained tree matches the 346 files of revision `3479729acb33b5f08cab4e34f08cf5ed28d2542d`. Its internal manifests contain 176 and 169 entries with overlap. Both are authenticated by the checks. The current proof variant, the two exterior scripts and the archived numerical logs match the preceding package.
- The [nine main run logs](logs/) from the current, retained, measurement and exterior stages recurred byte for byte as output blocks. Three optional exterior diagnostics matched their original logs separately. The first independent report describes its earlier extraction. The new audit materials and documentation increase the outer file count. Historical counts in replay logs describe their own inputs.
- The independent programs were also run against this distribution’s mathematical inputs. All fifteen text results in a fresh result directory matched the corresponding files in [independent/checks/results/](independent/checks/results/). These include the original sender cost, the corrected thirteen-panel trial, the graph using all directed edges, the six later switch corners and the exterior test. Commands are in [independent/checks/README.md](independent/checks/README.md).
- Five new H63 programs passed. They cover the local mask, the initial branches, the two departure stages, the starting geometry, and the early trial. See [H63/STATUS.md](localization/H63/STATUS.md) for the portions relying on reviewed original computations.
- The L63 checks cover the active symbolic identities, including the replacement for the absent historical Identity.py check, the compact and ray corrections, initial moment bounds, 61 support and trace updates, and the pre-budget comparison. See the [audit map](localization/README.md) for exact scope. In particular, the pre-budget calculation disables the last, later-conditioned comparison.
- A second joint solver passed at both 192 and 256 working bits. It uses polynomial lengths, first derivatives on the reference, finite differences of the full two-wing system, an exact dyadic preconditioner and projected interval inclusion. Its shared inputs are identified in [Joint.md](localization/Joint.md).
- The new [transition checks](localization/Transition.log) show a combined eleven-panel budget below 7.469 × 10⁻¹⁶ and a final relative mass error below .027. They use the switch and slope conclusions at their stated stages. The retained proof still uses the weaker original thresholds.
- [Localization.pdf](Localization.pdf) and [Proof.pdf](Proof.pdf) were compiled with Tectonic in cached mode from the included TeX files. The title and scope of the first independent report remain unchanged. The later H63 and L63 work answers its initial localization questions.

## What this does and does not imply

Given the analytic inequalities in the retained manuscript, its amendments, and the accompanying notes, the entry argument now supplies the hypotheses of the retained comparison for every minimizing law. It does not assume that a minimizer is symmetric, that its actions are bounded globally or that the trial sender is optimal. All geometric tests refer to one minimizing law, reflected as a whole when necessary. A restriction uses its original probability mass.

The high precision follows from a positive error budget and a lower bound on the omitted cost. The two final exterior calculations use different integral representations and share the same interval library. The independent computation uses a third calculation. Numerical agreement does not justify an omitted term, an invalid analytic estimate or an incorrect normalization. In particular the original receiver kernel estimates, integrated curvature and uniform interpolation bounds in the retained trial comparison have not all been independently rederived. There is no formal proof-assistant certificate. The bound is not a proof of an exact optimizer or of uniqueness.

## Reproducibility

Use the commands in [README.md](README.md). The numerical tests used Python 3.12.16, python-flint 0.9.0, assertions enabled and a C++17 compiler with undefined-behavior checks. The independent C++ compilation used the macOS 26.5 SDK. Selecting the host default 27.0 SDK failed with an unsupported architecture in the system linker. The successful build preserved the C++ code and compiler checks.

The outer SHA256SUMS covers the contents of this package, including nested manifests. Archived checksums are retained for the original inputs. The first audit's local interpreter path was abbreviated in its optional replay transcript and the corresponding checksum updated. A digest detects an altered distribution relative to a known digest. The proof itself is in the mathematical documents and inequalities.
