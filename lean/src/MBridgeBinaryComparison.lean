import MBridgeBinaryCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The closed-interval comparison from Lemma 4.6.
Endpoint derivatives are supplied as continuous one-sided traces.
The assumptions below require classical derivatives only in the interior. -/
noncomputable section
namespace MainPaper.Separation
open MeasureTheory Real Set
set_option maxHeartbeats 1500000

theorem comparison {s t l c : ℝ} (hst : s ≤ t) (hl : 0 < l)
    {E d dd ψ η : ℝ → ℝ}
    (hE : ContinuousOn E (Icc s t)) (hd : ContinuousOn d (Icc s t))
    (hψ : ContinuousOn ψ (Icc s t)) (hη : ContinuousOn η (Icc s t))
    (h1 : ∀ x ∈ Ioo s t, HasDerivAt E (d x) x)
    (h2 : ∀ x ∈ Ioo s t, HasDerivAt d (dd x) x)
    (h3 : ∀ x ∈ Ioo s t, HasDerivAt ψ (η x) x)
    (h4 : ∀ x ∈ Ioo s t, HasDerivAt η (-l * ψ x) x)
    (hc : ∀ x ∈ Ioo s t, c ≤ dd x + l*E x)
    (hn : ∀ x ∈ Ioo s t, 0 ≤ ψ x) :
    c*(∫ x in s..t, ψ x) ≤ (ψ t*d t-η t*E t) - (ψ s*d s-η s*E s) := by
  let W := fun x => ψ x*d x-η x*(E x-c/l)
  have hw : MonotoneOn W (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((hψ.mul hd).sub (hη.mul (hE.sub continuousOn_const)))
      (f':=fun x => ψ x*(dd x+l*E x-c)) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      refine HasDerivAt.hasDerivWithinAt ?_
      refine (((h3 x hx).mul (h2 x hx)).sub
        ((h4 x hx).mul ((h1 x hx).sub_const (c/l)))).congr_deriv ?_
      field_simp
      ring
    rw [interior_Icc]
    exact fun x hx => mul_nonneg (hn x hx) (sub_nonneg.mpr (hc x hx))
  have hi : IntervalIntegrable (fun x => -l * ψ x) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact continuousOn_const.mul hψ
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hη h4 hi
  rw [intervalIntegral.integral_const_mul] at hh
  have h := hw (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  unfold W at h
  field_simp at h
  exact le_of_mul_le_mul_left (by linarith only [h,congrArg (fun x => c*x) hh]) hl

#print axioms comparison
end MainPaper.Separation
