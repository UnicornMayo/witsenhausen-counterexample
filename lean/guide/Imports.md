# Using the reduced imports

Use `import WitsenhausenCore` for the main results, Appendices A–F, generalizations and revision proofs. For all independent checks too, build the optional modules and keep **`import WitsenhausenComplete`**. Module names have no `optional.` prefix.

## Direct imports

| Earlier import | What to use now |
| --- | --- |
| `XSiteInstance` | `AAction` supplies all seven site declarations, including `WitsExt.Site.local_cost`. Add `XFinite` for the separate finiteness lemmas previously brought in indirectly. The old import is optional. |
| `XReserve` | `EReserve` supplies both the general curvature comparison and its fixed-scale specialization. The optional `XReserve` module re-exports them. |
| `XBinaryTail` | Keep it for `Φ`, `W_negative` and `debit`. Import `EEndBinary` to get the previous tail, estimate and binary statements together. `XBinary` still supplies `WitsExt.Binary.binary_end` for positive spacings under the support and mass hypotheses. |
| `XContinueField`, `XContinueGeneral`, `XContinue`, `XContinueInstance` | Each still exports its own result. Import `EEndContinuation` for all four plus the Appendix E.7 benchmark statements, including `AppendixE.End.Ref.actual_reference`. |
| `AppendixEStatus` | `VerifiedABCDE` covers the primary results. The optional `AppendixEStatus` adds the trial, chart and input-axis checks. Add `EBitCells` and `EHCApply` if also using the table tactic or the unscaled recurrence. |
| `MainVerified`, `VerifiedABCDEF`, `XVerifiedE`, `XDLink`, `XPairDomain`, `LiveReview` | For the earlier diagnostic checks add `AppendixEStatus`, `EBitCells` and `EHCApply`, or use `WitsenhausenComplete`. |
| Other clients that need `stage_cells` or `Arg.Verified.heat` and `scalar` | Import `EBitCells` for the tactic or `EHCApply` for the unscaled recurrence. Both are optional. |

## Where the shared proofs now live

- **A** — `APrice` provides the benchmark and joint price. `AClipped` adds the clipped price and type-one shift. `AAction` adds the local comparison.
- **D** — `DOverlap` now supplies `ordered_means`. `DOverlapExtended` adds the extended result and `point_addition`. The earlier import paths and support-based names remain available.
- **E** — `EEndEstimate` now includes the posterior bound and `cdf96`. `EEndContinuation` imports the general E.7 argument. `EReferenceRadius` isolates the elementary radius estimates. `EReference` adds the general midpoint law and benchmark comparison.

## Scope of the comparison

The [import lookup](ImportChanges.tsv) covers 1,418 earlier imports including the separately built `LiveReview`. It lists direct changes, transitive gains and losses, and suggested imports. Of the 126 imports that lost indirect access, 121 lost optional checks and five lost E.4 or E.7 results.

The [declaration lookup](DeclarationMoves.tsv) identifies 79 explicitly named source declarations moved between files. All are still reachable through their old imports when the optional modules are available. These tables compare project source names and import paths. Compiler-generated names, notation, elaboration behavior and exact theorem types require separate checks.
