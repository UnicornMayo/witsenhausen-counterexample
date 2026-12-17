import ARisk

/-! The binary overlap penalty for a positive observation weight at the comparison site. -/
noncomputable section
namespace AppendixB
open MeasureTheory Real AppendixA

def pair (w : ℝ → ℝ) (d : ℝ) : ℝ :=
  ∫ y, d^2 / ((w y * phi y)⁻¹ + (phi (y-d))⁻¹)

theorem pair_int {w : ℝ → ℝ} (hw : ∀ y, 0 < w y) (hm : Measurable w) (d : ℝ) :
    Integrable (fun y => d^2 / ((w y * phi y)⁻¹ + (phi (y-d))⁻¹)) volume := by
  apply ((Tail.int_phi.comp_sub_right d).const_mul (d^2)).mono_nonneg
  · apply Measurable.aestronglyMeasurable
    unfold phi
    fun_prop
  · refine Filter.Eventually.of_forall fun y => ?_
    have := hw y
    have := phi_pos y
    have := phi_pos (y-d)
    positivity
  · refine Filter.Eventually.of_forall fun y => ?_
    change _ ≤ d^2 * phi (y-d)
    have ha := mul_pos (hw y) (phi_pos y)
    have hb := phi_pos (y-d)
    calc
      _ ≤ d^2 / (phi (y-d))⁻¹ := div_le_div_of_nonneg_left (sq_nonneg _)
        (inv_pos.mpr hb) (le_add_of_nonneg_left (inv_pos.mpr ha).le)
      _ = _ := div_inv_eq_mul _ _

end AppendixB
