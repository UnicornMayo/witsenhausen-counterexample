import ATransferPoint
import AIntegrate

/-! The observation-pair inequality holds without the outer cutoff. -/
noncomputable section
namespace AppendixA
open Real
set_option maxHeartbeats 1600000

def F (t y : ℝ) := baseD t y*(exp (5-y^2)/t^2)+(baseD t y-coeff t)/t^2
def part (t y : ℝ) := (U t y)^2 / (baseD t y * F t y)

theorem F_identity {t : ℝ} (ht : 0 < t) (y : ℝ) :
    F t y*t^2 = denom mask (coeff t) t y*(1+exp (5-y^2)) := by
  unfold F baseD denom mask
  field_simp
  ring

theorem F_pos {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) : 0 < F t y := by
  apply pos_of_mul_pos_left _ (sq_nonneg t)
  rw [F_identity ht]
  exact mul_pos (positive_denom ht hu y) (by positivity)

theorem part_identity {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) :
    excess t y *t^2 = coeff t * part t y := by
  have h := positive_denom ht hu y
  have hb := baseD_pos ht hu y
  have hf := F_pos ht hu y
  have he : (baseD t y - denom mask (coeff t) t y)*(1+exp (5-y^2)) = coeff t := by
    unfold baseD denom mask
    field_simp
    ring
  have hq := F_identity ht y
  unfold excess part
  field_simp
  linear_combination (U t y)^2 * (baseD t y - denom mask (coeff t) t y) * hq +
    (U t y)^2 * denom mask (coeff t) t y * he

theorem outer_new {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : 3 < y^2) :
    (excess t y+excess t (-y))/2 ≤ 1.062*coeff t*y^2/M t y := by
  rcases le_or_gt (y^2) 4 with h|h
  · refine (paired_central ht hu h).trans ?_
    exact div_le_div_of_nonneg_right (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by have := coeff_pos t ht hu; positivity)
        (by linarith))) (Pair.M_pos ht y).le
  rcases le_total 0 y with hp|hp
  · exact (paired_outer ht hu (y:=y) (by nlinarith)).2.2
  · have hh := (paired_outer ht hu (y:=-y) (by nlinarith)).2.2
    simpa only [neg_neg,neg_sq,show M t (-y)=M t y by simp [M],add_comm] using hh

theorem translation_transfer {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) :
    0 < F t y ∧ M t y*((part t y+part t (-y))/2) ≤
      1.068*(t*|y|)^2+(if |y| ≤ √3 then 1.2*(t^2/2)^2*(1-y^2) else 0) := by
  refine ⟨F_pos ht hu y,?_⟩
  rw [mul_pow,sq_abs]
  have he : |y| ≤ √3 ↔ y^2 ≤ 3 := by rw [le_sqrt (abs_nonneg _) (by norm_num),sq_abs]
  rw [if_congr he rfl rfl]
  have hb := coeff_pos t ht hu
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc, mul_comm (coeff t) (M t y),mul_assoc,← mul_div_assoc,mul_add,
    ← part_identity ht hu,← part_identity ht hu]
  split_ifs with hy
  · refine le_trans (le_of_eq (by ring : _ =
      (excess t y+excess t (-y))/2*M t y*t^2)) ((central_new ht hu hy).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hb.le
    linarith only [mul_le_mul_of_nonneg_right
      (show 0.3*t^2 ≤ 0.068 by nlinarith) (mul_nonneg (sq_nonneg t) (sq_nonneg y))]
  · have h := (le_div_iff₀ (Pair.M_pos ht y)).mp (outer_new ht hu (lt_of_not_ge hy))
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
      mul_nonneg hb.le (mul_nonneg (sq_nonneg t) (sq_nonneg y))]
#print axioms translation_transfer
end AppendixA
