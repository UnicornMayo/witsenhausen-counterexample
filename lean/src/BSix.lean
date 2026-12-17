import BEndpoints

/-! The six whole-interval estimates, with arbitrary signed spacings. -/
noncomputable section
namespace AppendixB
open Real AppendixA Trial

theorem pair_nonneg {w : ℝ → ℝ} (hw : ∀ y, 0 < w y) (d : ℝ) :
    0 ≤ pair w d :=
  MeasureTheory.integral_nonneg fun y =>
    div_nonneg (sq_nonneg _) (add_nonneg
      (inv_nonneg.mpr (mul_pos (hw y) (phi_pos _)).le) (inv_nonneg.mpr (phi_pos _).le))

theorem interval₀ {d : ℝ} (hl : 1.5 ≤ |d|) (hu : |d| ≤ 2) :
    |d|^2 * exp (-(0.1875*|d|^2)) / 2.122 ≤ pair (fun _ => 1) d :=
  endpoint equal good₀ (by norm_num) (by norm_num) hl hu left₀ right₀

theorem interval₁ {d : ℝ} (hl : 2 ≤ |d|) (hu : |d| ≤ 3.75) :
    |d|^2 * exp (-(0.153*|d|^2)) / 2.573 ≤ pair (fun _ => 1) d :=
  endpoint equal good₁ (by norm_num) (by norm_num) hl hu left₁ right₁

theorem interval₂ {d : ℝ} (hl : 3.75 ≤ |d|) (hu : |d| ≤ 5.86) :
    |d|^2 * exp (-(0.146*|d|^2)) / 2.835 ≤ pair (fun _ => 1) d :=
  endpoint equal good₂ (by norm_num) (by norm_num) hl hu left₂ right₂

theorem interval₃ {d : ℝ} (hl : 3.75 ≤ |d|) (hu : |d| ≤ 5.2) :
    |d|^2 * exp (-(0.111*|d|^2)) / 3.095 ≤ pair (fun y => 6*mask y) d :=
  endpoint weighted good₃ (by norm_num) (by norm_num) hl hu left₃ right₃

theorem interval₄ {d : ℝ} (hl : 5.2 ≤ |d|) (hu : |d| ≤ 5.7) :
    |d|^2 * exp (-(0.1345*|d|^2)) / 1.614 ≤ pair (fun y => 6*mask y) d :=
  endpoint weighted good₄ (by norm_num) (by norm_num) hl hu left₄ right₄

theorem interval₅ {d : ℝ} (hl : 5.7 ≤ |d|) (hu : |d| ≤ 6.4) :
    |d|^2 * exp (-(0.141*|d|^2)) / 1.32 ≤ pair (fun y => 6*mask y) d :=
  endpoint weighted good₅ (by norm_num) (by norm_num) hl hu left₅ right₅

private theorem near {t d : ℝ} (ht : 1.5 ≤ t) (hl : t ≤ |d|) (hu : |d| ≤ 2) :
    t^2 * (1 + -(0.1875*t^2) + (-(0.1875*t^2))^2/2 + (-(0.1875*t^2))^3/6) / 2.122 ≤
    pair (fun _ => 1) d := by
  refine le_trans ?_ (interval₀ (ht.trans hl) hu)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left (exp_three (-(0.1875*t^2))) (sq_nonneg t))
  have h : t^2 ≤ |d|^2*exp (-(0.1875*|d|^2)+0.1875*t^2) := by
    have hx := pow_le_pow_left₀ (by linarith : 0 ≤ t) hl 2
    have hy := pow_le_pow_left₀ (abs_nonneg d) hu 2
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-0.1875*|d|^2 by linarith),
      mul_le_mul_of_nonneg_left (add_one_le_exp (-(0.1875*|d|^2)+0.1875*t^2)) (sq_nonneg |d|)]
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (-(0.1875*t^2))).le
  rwa [mul_assoc,← exp_add,add_neg_cancel_right] at h'

theorem short_wall {d : ℝ} (hl : 1.5 ≤ |d|) (hu : |d| ≤ 2) :
    0.688 < pair (fun _ => 1) d :=
  lt_of_lt_of_le (by norm_num) (near le_rfl hl hu)

theorem short_wall' {d : ℝ} (hl : 1.8 ≤ |d|) (hu : |d| ≤ 2) :
    0.82 < pair (fun _ => 1) d :=
  lt_of_lt_of_le (by norm_num) (near (by norm_num) hl hu)

#print axioms interval₂
#print axioms interval₅
#print axioms short_wall
#print axioms short_wall'
end AppendixB
