# Independent Appendix E checks

The frozen build contains five groups that can be kept as a separate supplement. The following counts refer to the original integrated root. Each group retains its own declarations and hypotheses. They check stronger or different claims than the final cost bound.

| Import | Modules | Declarations | Theorem declarations | Scope |
| --- | ---: | ---: | ---: | --- |
| ETrialResult | 4 | 24 | 9 | `AppendixE.Lane.Trial.reference` verifies the five outer nominal Gaussian moments normalized by the center density for every mean in [0,17], with absolute error at most 2⁻⁶⁰. |
| EHCActual | 5 | 19 | 15 | `AppendixE.Lane.Chart.bivariate` encloses six heat derivatives on all three unit squares. `physical` and `oriented` use a physical edge and a valid face. |
| EBitAxes | 10 | 275 | 109 | `AppendixE.Lane.Geometry.all_faces` certifies both signed inputs on all three faces, including the reflected inner input. |
| EBitCells | 1 | 10 | 2 | `stage_cells` constructs proofs of a table check one memo entry at a time. The published sources never invoke this tactic. |
| EHCApply | 1 | 3 | 3 | `AppendixE.Series.Numeric.Arg.Verified.heat` and `scalar` cover the unscaled recurrence at order 76 and six output indices. |
| **Total** | **21** | **331** | **138** | **101 visible theorem declarations** |

The Lean dependency scan read all 58,054 declarations in 1,417 project modules, including private names and generated declarations. None of the other 57,723 declarations mentions any optional constant in its type or body. No declaration name occurs on both sides. The scan alone cannot rule out a dependency on elaboration, notation or tactics. The separate clean build and replay test that remaining question. See the [original scan](../baseline/Independence.txt) and the [new scan](../reports/optional/Independent.txt).

The three comparison charts still use the memoized output proofs in `EAtlasInner`, `EHCM1Output` and `EHCM2Output`. Their proof terms use `Stage.read`, `single`, `pairMemo` and `output` in `EBitMemo`. The scaled recurrence still uses `EHCScaled` primitives in `EHCBudget` and `EHCTrack`. The comparison, pair test, cost, stability and RMS proofs remain with the main build.

The standalone statements above remain useful for checking intermediate quantities and a second implementation. Their independent conclusions do not follow merely from the final bound. To use them, include the corresponding imports listed in the table in addition to the reduced package. The archived interface and retention checks require those imports for the trial, chart and input diagnostics.

The four additional files in the optional directory are entry points or checks of existing declarations. They introduce no new project theorems.

- `AppendixEStatus` collects the original Appendix E checks.
- `XSiteInstance` re-exports the site results and checks their axioms.
- `XReserve` re-exports both scales of the curvature comparison.
- `WitsenhausenComplete` restores the complete public interface.

The [import guide](Imports.md) describes access through individual modules.
