import XShift
import AAction

/-! Instantiation on the Type 1 branch with the clipped shift. -/
noncomputable section
namespace WitsExt.Site
open Set AppendixC.Source
set_option maxHeartbeats 1800000

open AppendixA in
/-- The general construction produces the original site predicate and
additionally certifies the risk on the whole segment. -/
theorem estimator_type_one {g : ℝ → ℝ} {m : ℝ}
    (hg : Estimator g) (hl : IsLocalMin (risk g) m) (hp : risk g m ≤ 0.11) :
    ∃ z, AppendixA.Site g m true z (mark g z) ∧ |m-z| ≤ |z|/76 ∧
      ∀ x ∈ uIcc m z, risk g x < 0.12 := by
  have h := hl.hasDerivAt_eq_zero (hg.risk_diff m)
  obtain ⟨z,hz,hmatch,hnear,hbound,hshift,hseg,hfirst⟩ :=
    type_one hg.risk_diff hg.slope_diff h hp (fun x => (hg.curvature x (hg.int_curve x)).2)
  refine ⟨z,⟨h,?_⟩,hshift,hseg⟩
  simp only [↓reduceIte]
  exact ⟨hp,hz,hmatch,hnear,hbound,(hseg z right_mem_uIcc).le,trivial,hfirst⟩

#print axioms type_one
#print axioms estimator_type_one
end WitsExt.Site
