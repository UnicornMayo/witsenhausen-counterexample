import BProjection

/-! Weighted two-action lower bounds for the full and projected receiver risks. -/
noncomputable section
namespace AppendixB
open MeasureTheory Real AppendixA Set
set_option maxHeartbeats 1500000

variable {g w : ℝ → ℝ} {z s : ℝ}

/-- Weighted least squares, including the exact gap for any other estimate. -/
theorem binary_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z s v : ℝ) :
    a * (v-z)^2 + b * (v-s)^2 =
      (s-z)^2 / (a⁻¹+b⁻¹) + (a+b)*(v-(a*z+b*s)/(a+b))^2 := by
  rw [show a⁻¹+b⁻¹ = (a+b)/(a*b) by field_simp; ring]
  field_simp
  ring

theorem binary_point (g : ℝ → ℝ) (hw : ∀ y, 0 < w y) (z s y : ℝ) :
    (s-z)^2 / ((w y * phi y)⁻¹ + (phi (y-(s-z)))⁻¹) ≤
      w y * riskAt g z y + riskAt g s (y-(s-z)) := by
  have ha := mul_pos (hw y) (phi_pos y)
  have hb := phi_pos (y-(s-z))
  unfold riskAt err
  rw [show s+(y-(s-z)) = z+y by ring]
  have h := binary_identity ha hb z s (g (z+y))
  linarith only [h,mul_nonneg (add_pos ha hb).le
    (sq_nonneg (g (z+y)-(w y*phi y*z+phi (y-(s-z))*s)/(w y*phi y+phi (y-(s-z)))))]

theorem pair_le_weighted (hg : Estimator g) (hw : ∀ y, 0 < w y) (hm : Measurable w)
    (hi : Integrable (fun y => w y * riskAt g z y) volume) (s : ℝ) :
    pair w (s-z) ≤ (∫ y, w y * riskAt g z y) + risk g s := by
  have hj := (hg.int_risk s).comp_sub_right (s-z)
  rw [risk,← integral_sub_right_eq_self (riskAt g s) (s-z),← integral_add hi hj]
  exact integral_mono (pair_int hw hm _) (hi.add hj) (binary_point g hw z s)

theorem pair_le_risk (hg : Estimator g) (z s : ℝ) :
    pair (fun _ => 1) (s-z) ≤ risk g z + risk g s := by
  simpa only [one_mul,risk] using pair_le_weighted hg (w:=fun _ => 1)
    (fun _ => one_pos) measurable_const (z:=z) ((hg.int_risk z).const_mul 1) s

theorem pair_le_mark (hg : Estimator g) (z s : ℝ) :
    pair (fun y => 6*mask y) (s-z) ≤ 6 * mark g z + risk g s := by
  have hi : Integrable (fun y => 6*mask y * riskAt g z y) volume := by
    simpa only [mul_assoc,markAt] using (hg.int_mark z).const_mul 6
  have hp := pair_le_weighted hg (w:=fun y => 6*mask y)
    (fun _ => by unfold mask; positivity) (by unfold mask; fun_prop) hi s
  simpa only [mul_assoc,mark,markAt,integral_const_mul] using hp

theorem pair_le_project (hg : Estimator g) (z s : ℝ) :
    pair (fun _ => 1) (s-z) ≤ risk g z + risk (project s z g) s :=
  (pair_le_risk (project_estimator hg s z) z s).trans
    (add_le_add (project_risk hg right_mem_uIcc) le_rfl)

theorem pair_le_project_mark (hg : Estimator g) (z s : ℝ) :
    pair (fun y => 6*mask y) (s-z) ≤ 6 * mark g z + risk (project s z g) s :=
  (pair_le_mark (project_estimator hg s z) z s).trans
    (add_le_add (mul_le_mul_of_nonneg_left (project_mark_le hg s z) (by norm_num)) le_rfl)

#print axioms pair_le_project
#print axioms pair_le_project_mark
end AppendixB
