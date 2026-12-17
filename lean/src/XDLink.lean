import XVerifiedE
import DStrict

/-! Joint continuation and midpoint comparison for a single representative
of a minimizing policy and every risk center nearest to zero. -/
noncomputable section
namespace WitsExt
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD AppendixE
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- The regular version selected by the RMS theorem already supplies the
continuation at the chosen center. Sharpen it before unpacking the records. -/
theorem cor_mid_rms_strict {S g A f : ℝ → ℝ}
    (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g)
    (ha : Measurable A) (hf : Measurable f)
    (hu : J A f < ENNReal.ofReal 0.166922310095540648) :
    ENNReal.ofReal 0.1669091 ≤ J S g ∧
    (∃ m, NearestZero (receiver S) m) ∧
    ∃ T, RegularVersion S T (receiver S) ∧ ∀ m, NearestZero (receiver S) m →
      StrictContinued T (receiver S) m ∧
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧
        Price.Conclusions S p q z l r ∧
        Real.sqrt (total (fun e => e.density * (e.d - benchmark.ref e.mid)^2) (l++r) /
          total Edge.density (l++r)) < 0.040 := by
  obtain ⟨hl,hn,T,hv,hr⟩ := cor_mid_rms hs hg ho ha hf hu
  exact ⟨hl,hn,T,hv,fun m hm => ⟨(hv.2 m hm).2.sharpen,hr m hm⟩⟩

#print axioms cor_mid_rms_strict
end WitsExt
