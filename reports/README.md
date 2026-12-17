# Verification reports

The paper’s Lean results, the supplement’s numerical calculations and the refined optimality-gap estimate have distinct scopes. Each has its own verification record.

| Evidence | What to inspect |
| --- | --- |
| Lean results and assumptions | [Verification summary](Witsenhausen-Reduced-Verification.txt), [theorem map](../lean/guide/Main.md), [assumptions](../lean/guide/Assumptions.md) and [Lean signatures](../lean/reports/interfaces/Guarantees.txt) |
| Clean builds and independent kernel replay | [Build](../lean/reports/build.log), [primary replay](../lean/reports/kernel/Replay.txt), [optional replay](../lean/reports/optional/Replay.txt) and [axiom audit](../lean/reports/audit.log) |
| Compatibility with the frozen Lean baseline | [Changes to proofs](../lean/guide/Reduction.md), [public declaration comparison](../lean/reports/comparison-full/Signatures.txt) and [full comparison log](../lean/reports/compare-full.log) |
| Supplement S1–S5 | [Published PDF](../supplement/supplement.pdf), [numerical program](../checks/Supplement.py), [expected output](../Verification.txt) and [source checksums](Supplement.sha256) |
| Refined optimality gap | [Original verification record](../verification/VERIFICATION.md), [precision note](../verification/PRECISION.md) and [proof dependencies](../verification/localization/README.md) |

## Source revisions

- The [Lean statement review](../lean/guide/Revision.md) covers manuscript revision `fd003a2970e0cfb8b74061fb93a2a92fe4aa1439`. The directory `lean/` contains the unpacked reduced release, including the guide, sources, optional checks and reports.
- The [supplement](../supplement/supplement.tex) and [numerical verifier](../checks/Supplement.py) come from manuscript revision `0b45a45ac7d66fd0e291187672528817f247d96f`. Only the supplement PDF, its root TeX file and its four subject files changed between these two revisions. The main paper, numerical program and expected output were unchanged.
- The original research package in `verification/` is the tree from [commit dfe562b](https://github.com/UnicornMayo/witsenhausen-counterexample/commit/dfe562b8acc9061a3d8fa4631bf42b599929f825). The path `verification/current/` is local to that snapshot. Use the top-level `supplement/` and `checks/` directories for the accompanying paper.

## Integrity checks

Run these commands in the repository root. The Lean summary records the archive hashes from the original verification. For the unpacked Git checkout use the file manifests below.

```sh
(cd lean && shasum -a 256 -c SHA256SUMS)
shasum -a 256 -c reports/Supplement.sha256
python3.12 -B verification/verify.py integrity
```

For the upload, the supplement was independently compiled with Tectonic. All 32 pages had matching extracted text. The full numerical run used Python 3.12.16 with assertions enabled and python-flint 0.9.0. Its output matched `Verification.txt` byte for byte. See the [reproduction instructions](../README.md#run-the-checks).
