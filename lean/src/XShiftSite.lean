import XShift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The site-selection result for a twice continuously differentiable risk,
and its specialization to the clipped shift used in Appendix A. -/
noncomputable section
namespace WitsExt.Site
open Set
set_option maxHeartbeats 1500000
variable {e d τ : ℝ → ℝ} {m P κ a B z : ℝ}

/-- The risk rises when moving away from the stationary point on either side. -/
theorem inward_risk
    (he : ∀ x, HasDerivAt e (d x) x) (hd : MonotoneOn d (uIcc m z))
    (hm : d m = 0) {x y : ℝ} (hx : x ∈ uIcc m z) (hy : y ∈ uIcc m x) :
    e y ≤ e x := by
  have hc : Continuous e := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  rcases le_total m z with h|h
  · rw [uIcc_of_le h] at hd hx
    rw [uIcc_of_le hx.1] at hy
    have hm' : MonotoneOn e (Icc m z) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m z) hc.continuousOn
        (f':=d) (fun x _ => (he x).hasDerivWithinAt)
      intro w hw
      rw [←hm]
      exact hd (left_mem_Icc.mpr h) (interior_subset hw) (interior_subset hw).1
    exact hm' ⟨hy.1,hy.2.trans hx.2⟩ hx hy.2
  rw [uIcc_of_ge h] at hd hx
  rw [uIcc_of_ge hx.2] at hy
  have hm' : AntitoneOn e (Icc z m) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z m) hc.continuousOn
      (f':=d) (fun x _ => (he x).hasDerivWithinAt)
    intro w hw
    rw [←hm]
    exact hd (interior_subset hw) (right_mem_Icc.mpr h) (interior_subset hw).2
  exact hm' hx ⟨hx.1.trans hy.1,hy.2⟩ hy.1

/-- Appendix A, “Choosing the site”. The shift is bounded only along the
actual search segment. The last clause chooses the first equality and
makes no assertion of uniqueness further toward zero. -/
theorem shift_of_localMin
    (he : ContDiff ℝ 2 e) (hm : IsLocalMin e m) (hp : e m < P)
    (hk : 0 < κ) (ha : 0 < a)
    (hcurv : ∀ x ∈ uIcc m 0, e x ≤ P → κ ≤ deriv (deriv e) x)
    (hτ : Continuous τ) (hτ0 : τ 0 = 0) (hsign : ∀ x, 0 ≤ x * τ x)
    (hB : ∀ x ∈ uIcc m 0, |τ x| ≤ B)
    (hsharp : 4*a^2*B^2 < 2*κ*(P-e m)) :
    ∃ z ∈ uIcc m 0, deriv e z = -(2*a)*τ z ∧ |m-z| ≤ 2*a*|τ z|/κ ∧
      (∀ x ∈ uIcc m z, e x < P ∧ κ*|m-x| ≤ |deriv e x| ∧
        2*κ*(e x-e m) ≤ (deriv e x)^2 ∧ ∀ y ∈ uIcc m x, e y ≤ e x) ∧
      ∀ x ∈ uIcc m z, deriv e x = -(2*a)*τ x → x = z := by
  have he' (x : ℝ) := (he.differentiable (by norm_num) x).hasDerivAt
  have hd := he.differentiable_deriv_two
  have hm' := hm.hasDerivAt_eq_zero (he' m)
  obtain ⟨z,hz,hroot,hbound,hseg,hfirst⟩ :=
    shift he' hd.continuous hm' hp hk ha.le
      (fun x hx h => ⟨_,(hd x).hasDerivAt,hcurv x hx h.le⟩)
      hτ (hsign m) hτ0 hB hsharp
  refine ⟨z,hz,hroot,hbound,?_,hfirst⟩
  have hmono : MonotoneOn (deriv e) (uIcc m z) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hd.continuous.continuousOn
      (f':=deriv (deriv e)) (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ uIcc m z := interior_subset hx
    exact hk.le.trans (hcurv x (uIcc_subset_uIcc left_mem_uIcc hz hx') (hseg x hx').1.le)
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hseg x hx
  exact ⟨h₁,h₂,h₃,fun _ hy => inward_risk he' hmono hm' hx hy⟩

#print axioms shift_of_localMin
end WitsExt.Site
