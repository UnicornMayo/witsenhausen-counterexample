import BBase

/-! Moving the Gaussian observation weight through the harmonic mean. -/
noncomputable section
namespace AppendixB
open MeasureTheory Real AppendixA
set_option maxHeartbeats 1500000

def transfer (w d : ℝ) := exp (5-d^2/4)/w

lemma transfer_pos {w : ℝ} (hw : 0 < w) (d : ℝ) : 0 < transfer w d := by
  unfold transfer
  positivity

theorem unmask_identity {w : ℝ} (hw : 0 < w) (d y : ℝ) :
    (w * mask y * phi y)⁻¹ + (phi (y-d))⁻¹ =
    (w * phi y)⁻¹ + (1 + transfer w d * exp (-(y-d/2)^2)) / phi (y-d) := by
  have hp := phi_pos y
  have hq := phi_pos (y-d)
  have hh : exp (5-y^2)*phi (y-d) =
      exp (5-d^2/4)*exp (-(y-d/2)^2)*phi y := by
    unfold phi
    rw [← mul_div_assoc,← mul_div_assoc,← exp_add,← exp_add,← exp_add]
    ring_nf
  unfold transfer mask
  field_simp
  ring_nf at hh ⊢
  linarith only [hh]

theorem unmask_point {w : ℝ} (hw : 0 < w) (d y : ℝ) :
    d^2 / (((w*(1+transfer w d))*phi y)⁻¹ + (phi (y-d))⁻¹) / (1+transfer w d) ≤
    d^2 / ((w * mask y * phi y)⁻¹ + (phi (y-d))⁻¹) := by
  have hp := phi_pos y
  have hq := phi_pos (y-d)
  have hm : 0 < mask y := by unfold mask; positivity
  have hr := transfer_pos hw d
  rw [div_div]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [unmask_identity hw d y,add_mul,inv_mul_eq_div,inv_mul_eq_div,
    show (1+transfer w d) / (w*(1+transfer w d)*phi y) = (w*phi y)⁻¹ by field_simp]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_of_le_one_right hr.le (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))) hq.le)

/-- The weighted pair is bounded below by a constant-weight pair.
This holds for every positive site multiplier and every signed displacement. -/
theorem unmask {w : ℝ} (hw : 0 < w) (d : ℝ) :
    pair (fun _ => w*(1+transfer w d)) d / (1+transfer w d) ≤
    pair (fun y => w * mask y) d := by
  have hr := transfer_pos hw d
  have hi := pair_int (w:=fun _ => w*(1+transfer w d)) (fun _ => by positivity)
    measurable_const d
  have hj := pair_int (w:=fun y => w * mask y) (fun y => by unfold mask; positivity)
    (by unfold mask; fun_prop) d
  unfold pair
  rw [← integral_div]
  exact integral_mono (hi.div_const _) hj (unmask_point hw d)

#print axioms unmask_identity
#print axioms unmask
end AppendixB
