# Witsenhausen’s counterexample · Reduced Lean edition

Use **`import WitsenhausenCore`** for the 25 main results, Algorithm 1, Appendices A–F, their generalizations and the final revision proofs. Use **`import WitsenhausenComplete`** for the same results plus the independent checks. Both entry points were clean-built, kernel-replayed and audited. The original verified package is unchanged.

## What changed

The primary build has **1,395 modules**, down from 1,418 including the former revision companion. It contains 146,803 lines of Lean, down from 148,135. The optional directory retains 21 independent modules and four entry points or compatibility imports. Two new modules isolate the numerical radius and provide the primary entry point.

- [Shared proofs and retained arguments](guide/Reduction.md) explains how the general results now prove the benchmark statements in A, D and E.
- [Optional checks](guide/Optional.md) covers the trial moments, comparison charts, input geometry, alternative table tactic and unscaled recurrence.
- [Import guide](guide/Imports.md) lists affected clients. In particular, clients that relied on indirect imports through `XBinaryTail` or the four `XContinue` layers can add `EEndBinary` or `EEndContinuation`. The complete entry point provides the full interface.
- [Source comparison](reports/SourceComparison.tsv) records the hashes, line counts and byte counts for every file. The [original module index](baseline/Origins.tsv) documents the inputs to the prior release.

## Guarantees and assumptions

The proof gives **0.1669091 for every measurable minimizing pair**. Transfer to all policies assumes classical attainment. Joint stability and the optimal-sender results keep the measurable competitor premise of at most 0.16692231009566. The 0.01% comparison and the strict density-weighted RMS bound below 0.040 require a competitor below 0.166922310095540648. The separate existence theorem and the numerical feasible-policy certificate are external. See the [assumption map](guide/Assumptions.md) and [exact Lean statements](reports/interfaces/Guarantees.txt).

The statement map follows the verified baseline through manuscript revision `fd003a2970e0cfb8b74061fb93a2a92fe4aa1439`. This reduction uses the same target. The [revision notes](guide/Revision.md) record the scope of the simultaneous variation calculation and the surrounding assumptions in A.1.

[Main results](guide/Main.md) · [Comparison and benchmark](guide/Comparison.md) · [Gaussian tests](guide/Gaussian.md) · [Grid and Bellman](guide/Grid.md) · [A, E and F](guide/Appendices-AEF.md) · [B–D](guide/Appendices-BCD.md)

## Verified coverage

| Build | Modules | Declarations | Theorem declarations |
| --- | ---: | ---: | ---: |
| Frozen baseline with revision companion | 1,418 | 58,069 | 40,352 |
| Reduced primary build | 1,395 | 57,722 | 40,198 |
| Optional additions | 25 | 331 | 138 |
| Complete reduced edition | 1,420 | 58,053 | 40,336 |

Per-module counts include generated helpers and repeated declarations. The complete edition has 16 fewer theorem declarations after regeneration. It preserves **all 39,783 distinct public names** in the baseline, including 23,315 theorem names. The extra public theorem `WitsExt.Curvature.score.eq_1` records the defining equation of the general curvature score.

- [x] [Built all primary modules](reports/build.log) from an empty directory with no project objects on the search path. The [optional build](reports/optional.log) imported only the new primary build and pinned libraries.
- [x] [Replayed every primary module](reports/kernel/Replay.txt) in dependency order, starting without any primary modules. The [optional replay](reports/optional/Replay.txt) started with the verified primary dependencies and no optional modules loaded. Lean skipped only generated non-theorem recursion helpers, 94 primary and one optional. Every theorem was present at its declared type.
- [x] [LeanChecker](reports/kernel/CheckImports.txt) separately checked 138 primary modules including those with repeated generated names. It also replayed [all optional modules](reports/optional/CheckImports.txt) and [six additional consumer tests](reports/consumers/Replay.txt).
- [x] [Audited every theorem](reports/optional/All.txt) and checked the [primary audit](reports/audit.log). Only `propext`, `Classical.choice` and `Quot.sound` occur. The [dependency scan](reports/optional/Independent.txt) checked all primary declarations, including private and generated constants.
- [x] [Compared public names, types and non-theorem values](reports/comparison-full/Signatures.txt) directly against the original build. The 46 changed public proof terms retain the same statements. Sixteen raw type expressions differ in binder metadata. The Lean types, names of outer arguments after removal of hygienic scopes, argument annotations and axiom sets match.
- [x] [Checked 45 direct dependencies](reports/comparison-core/Shared.txt) and [compared 44 interface outputs](reports/compare-full.log). The only output change is the E.4 dependency count of 47,332 in place of 47,334. All 20 frozen main outputs matched exactly.

## Reproduce the checks

Use Python 3, a POSIX shell, Git, `shasum`, Lean 4.34.0-rc1 at `3447a668783dbce1a8fdb97101dd067687b2b418` and built Mathlib at `d77ef0741c6da1ff12df68fb4145ea0ae0850c54`. The [toolchain record](reports/Toolchain.txt) lists the tested versions. On another machine set `LEAN_BIN` to the Lean executable directory and `LEAN_PACKAGES` to the Lake packages directory containing the Git checkout named `mathlib` and its sibling libraries, built under `.lake/build/lib/lean`.

Run one of these commands from the extracted package directory. Each invocation creates a temporary build directory unless an empty output path is specified. The first checks the primary edition. The second includes the optional modules.

```sh
sh recheck.sh
JOBS=6 sh recheck.sh --full /absolute/path/to/new-directory
```

The default is four single-threaded Lean workers. The original run used six. The package contains no precompiled project objects. The public fingerprints and axiom sets for the baseline are in [baseline/Public.tsv](baseline/Public.tsv). For the additional comparison of stored Lean expressions, supply `BASELINE_BUILD` with the output directory of the original verified package’s `recheck.sh` run.

```sh
BASELINE_BUILD=/absolute/path/to/baseline-build sh recheck.sh --full
```

These original objects are read only as comparison data. The compiler and the kernel replay never import them. After verification, the primary project library is in `project` under the chosen build directory. Add `optional/project` to Lean’s search path for the complete entry point.
