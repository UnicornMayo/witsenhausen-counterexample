import DScoreSource

/-! Scalar exclusion at a switch. The rational Mills majorant is decreasing,
while the majorant multiplied by its argument increases. This lets us
compare both rows to a single endpoint without differentiating the hazard. -/
noncomputable section
namespace AppendixD.Switch
open Real AppendixA.Finish
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

theorem R_charge {x X : ℝ} (hx : 0 < x) (h : x ≤ X) :
    R x ≤ R X * exp ((X-x)/x) := by
  have hX := hx.trans_le h
  have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((X-x)/x)) (R_pos hX).le
  refine le_trans ?_ h₀
  rw [show (X-x)/x+1 = X/x by field_simp; ring]
  unfold R
  field_simp
  nlinarith only [mul_self_le_mul_self hx.le h]

theorem upper_first {y r C T U : ℝ} (hy : 0 ≤ y)
    (hs : (y+4.40)/25+1/(y+2.20) ≤ 0.70) (hr : 2.20 ≤ r) (hr' : r ≤ 4.40)
    (ht : T ≤ U-0.70*(4.40-r)) :
    5 * R ((y+r)/5) * exp (T-C-drift y r) ≤
    5 * R ((y+4.40)/5) * exp (U-C-drift y 4.40) := by
  have hc := R_charge (by linarith : 0 < (y+r)/5) (by linarith : (y+r)/5 ≤ (y+4.40)/5)
  have he : ((y+4.40)/5-(y+r)/5)/((y+r)/5) ≤ (4.40-r)*(1/(y+2.20)) := by
    rw [show ((y+4.40)/5-(y+r)/5)/((y+r)/5) = (4.40-r)*(1/(y+r)) by
      have hp : 0 < y+r := by linarith
      field_simp
      ring]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith)
      (by linarith)) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num :
    (0:ℝ) ≤ 5)) (exp_pos _).le) ?_
  rw [←mul_assoc 5,mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (R_pos (by linarith)).le)
  rw [exp_le_exp,drift,drift]
  linarith only [he,ht,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr'),sq_nonneg (4.40-r)]

theorem upper_second {y r T : ℝ} (hy : 0 ≤ y) (hr : 2.20 ≤ r) (ht : T ≤ 3.64) :
    5 * R ((y+r)/5) * exp (T-2.20-drift y r) ≤
    5 * R ((y+2.20)/5) * exp (3.64-2.20-drift y 2.20) := by
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (R_anti (by linarith) (by linarith)) (by norm_num)) (exp_le_exp.mpr ?_) (exp_pos _).le
      (mul_nonneg (by norm_num) (R_pos (by linarith)).le)
  unfold drift
  linarith only [ht,mul_le_mul_of_nonneg_left hr hy, mul_self_le_mul_self (by norm_num) hr]

theorem lower_low : 4.45 < lower 7.50 2.70 := by norm_num [lower]
theorem lower_high : 3.67 < lower 10.90 2.08 := by norm_num [lower]

theorem upper_first_low {r T : ℝ} (hr : 2.20 ≤ r) (hr' : r ≤ 4.40)
    (ht : T ≤ 4.04-0.70*(4.40-r)) :
    5 * R ((7.50+r)/5) * exp (T-1.50-drift 7.50 r) < 4.28 := by
  have hu := upper_first (y:=7.50) (C:=1.50) (by norm_num) (by norm_num) hr hr' ht
  have he : exp (4.04-1.50-drift 7.50 4.40) ≤ 2.30 := by
    apply exp_upper <;> norm_num [drift,trial]
  exact hu.trans_lt ((mul_le_mul_of_nonneg_left he (by norm_num [R])).trans_lt (by norm_num [R]))

theorem upper_first_high {r T : ℝ} (hr : 2.20 ≤ r) (hr' : r ≤ 4.40)
    (ht : T ≤ 4.18-0.70*(4.40-r)) :
    5 * R ((10.90+r)/5) * exp (T-1-drift 10.90 r) < 3.61 := by
  have hu := upper_first (y:=10.90) (C:=1) (by norm_num) (by norm_num) hr hr' ht
  have he : exp (4.18-1-drift 10.90 4.40) ≤ 2.40 := by
    apply exp_upper <;> norm_num [drift,trial]
  exact hu.trans_lt ((mul_le_mul_of_nonneg_left he (by norm_num [R])).trans_lt (by norm_num [R]))

theorem upper_second_low {r T : ℝ} (hr : 2.20 ≤ r) (ht : T ≤ 3.64) :
    5 * R ((7.50+r)/5) * exp (T-2.20-drift 7.50 r) < 4.40 := by
  have hu := upper_second (y:=7.50) (by norm_num) hr ht
  have he : exp (3.64-2.20-drift 7.50 2.20) ≤ 2 := by
    apply exp_upper <;> norm_num [drift,trial]
  exact hu.trans_lt ((mul_le_mul_of_nonneg_left he (by norm_num [R])).trans_lt (by norm_num [R]))

theorem upper_second_high {r T : ℝ} (hr : 2.20 ≤ r) (ht : T ≤ 3.64) :
    5 * R ((10.90+r)/5) * exp (T-2.20-drift 10.90 r) < 2.58 := by
  have hu := upper_second (y:=10.90) (by norm_num) hr ht
  have he : exp (3.64-2.20-drift 10.90 2.20) ≤ 1.5 := by
    apply exp_upper <;> norm_num [drift,trial]
  exact hu.trans_lt ((mul_le_mul_of_nonneg_left he (by norm_num [R])).trans_lt (by norm_num [R]))

theorem chord_low {r e : ℝ} (hr : 2.20 ≤ r) (hr' : r ≤ 4.40) (h₀ : 0 ≤ e)
    (he : e ≤ 0.11+0.04*r^2) : 4.29*√e ≤ 4.04-0.70*(4.40-r) := by
  have hp := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')
  have hs : (4.29*√e)^2 ≤ (4.04-0.70*(4.40-r))^2 := by
    rw [mul_pow,sq_sqrt h₀]
    linarith only [he,hp,hr,hr']
  exact le_of_sq_le_sq hs (by linarith)

theorem chord_high {r e : ℝ} (hr : 2.20 ≤ r) (hr' : r ≤ 4.40) (h₀ : 0 ≤ e)
    (he : e ≤ 0.17+0.04*r^2) : 4.29*√e ≤ 4.18-0.70*(4.40-r) := by
  have hp := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')
  have hs : (4.29*√e)^2 ≤ (4.18-0.70*(4.40-r))^2 := by
    rw [mul_pow,sq_sqrt h₀]
    linarith only [he,hp,hr,hr']
  exact le_of_sq_le_sq hs (by linarith)

theorem second_cap {e : ℝ} (h₀ : 0 ≤ e) (he : e ≤ 0.212) : 7.90*√e ≤ 3.64 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt h₀]
  linarith only [he]

#print axioms upper_first_low
#print axioms upper_first_high
#print axioms upper_second_low
#print axioms upper_second_high
end AppendixD.Switch
