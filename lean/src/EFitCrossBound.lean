import EFitCross
import EFitDiagBound
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace AppendixE.Fit
open Real AppendixA
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem cross_cap {t v u w d : ℝ} (ht : Vert t v) (hu : Vert u w) (hd : 5.8 ≤ d) (x : ℝ) :
    C t v u w d x ≤ 52*exp (d-5.8+(x-d/2)^2/2) := by
  have hE : exp10 (d-5.8) ≤ exp (d-5.8) := by
    apply le_trans _ (sum_le_exp_of_nonneg (sub_nonneg.mpr hd) 11)
    norm_num [exp10,Finset.sum_range_succ,Nat.factorial]
  have hp (x : ℝ) : coeff x ≤ 52*exp (x^2/2) := by
    have h₁ : 0 ≤ (x^2-29/9)^2 := sq_nonneg _
    have h₂ := sum_le_exp_of_nonneg (show 0 ≤ x^2/2 by positivity) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h₂
    unfold coeff
    linarith only [h₁,h₂,show 0 ≤ x^6 by positivity,show 0 ≤ x^8 by positivity,
      show 0 ≤ x^10 by positivity]
  rw [exp_add,← mul_assoc,mul_comm (52:ℝ),mul_assoc]
  exact (cross_tests ht hu d x (by linarith)).trans
    (mul_le_mul hE (hp _) (by unfold coeff; positivity) (exp_pos _).le)

def E (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24

theorem E_le {x : ℝ} (h : 0 ≤ x) : E x ≤ exp x := by
  apply le_trans _ (sum_le_exp_of_nonneg h 5)
  norm_num [E,Finset.sum_range_succ,Nat.factorial]

def rate (d : ℝ) := 52 / √(2*π) * exp (d-5.8-d^2/8)

private theorem init : π/2*rate 5.8 ≤ 5.8*0.084 := by
  have h₁ : π/2*(52/√(2*π)) ≤ 32.61 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₂ : (π/2*52)^2 ≤ (32.61*√(2*π))^2 := by
      rw [mul_pow (32.61:ℝ),sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right pi_lt_d4.le pi_pos.le]
    nlinarith [pi_pos,sqrt_nonneg (2*π)]
  have h₃ : 32.61 ≤ 5.8*0.084*exp 4.205 := by
    rw [show (4.205:ℝ) = (4:ℕ)*1+0.205 by norm_num,exp_add,exp_nat_mul]
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
      (E_le (by norm_num : 0 ≤ (0.205:ℝ))) (by unfold E; positivity) (by positivity)
    unfold E at h
    linarith
  unfold rate
  rw [show (5.8:ℝ)-5.8-5.8^2/8 = -4.205 by norm_num,exp_neg,←div_eq_mul_inv,
    ←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  exact h₁.trans h₃

def inc (z : ℝ) := 0.45*z+z^2/8

private theorem chord (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0.084 ≤ (0.084-0.059*x)*(1+1.54*x*5/29)*E (inc (1.54*x)) := by
  have hb : 0 ≤ 1-x := by linarith
  rw [← sub_nonneg,show (0.084-0.059*x)*(1+1.54*x*5/29)*E (inc (1.54*x))-0.084 =
      (155987/7250000) * x^1 * (1-x)^9 + (2865418441/14500000000) * x^2 * (1-x)^8 + (398867033549/500000000000) * x^3 * (1-x)^7 + (107341295003922203/58000000000000000) * x^4 * (1-x)^6 + (3135048673288954289/1160000000000000000) * x^5 * (1-x)^5 + (7391002326125513571/2900000000000000000) * x^6 * (1-x)^4 + (1057828946838417745999/696000000000000000000) * x^7 * (1-x)^3 + (14669272570076056751521/27840000000000000000000) * x^8 * (1-x)^2 + (46170201550058103436199/556800000000000000000000) * x^9 * (1-x)^1 + (11883925199936504949/14848000000000000000000) * x^10 * (1-x)^0 by unfold E inc; ring]
  positivity
theorem rate_cap {d : ℝ} (hd : 5.8 ≤ d) : π/2 * rate d / d ≤ cross d := by
  let v := min d 7.34
  let x := (v-5.8)*50/77
  have hl : 5.8 ≤ v := le_min hd (by norm_num)
  have hu : v ≤ 7.34 := min_le_right _ _
  have hu' : v ≤ d := min_le_left _ _
  have h₁ : 0 ≤ x := by unfold x; linarith
  have h₂ : x ≤ 1 := by unfold x; linarith
  have hm := chord x h₁ h₂
  have hE : E (inc (1.54*x)) ≤ exp (inc (d-5.8)) := by
    apply (E_le (by unfold inc; positivity)).trans
    apply exp_le_exp.mpr
    unfold inc x
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hl)]
  have h₃ := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ (0.084-0.059*x)*(1+1.54*x*5/29) by
      apply mul_nonneg (by linarith) (by positivity))
  have hh : 5.8*0.084 ≤ cross d * d * exp (inc (d-5.8)) := by
    change 5.8*0.084 ≤ (0.084-0.059*x) * d * _
    have hi := mul_le_mul_of_nonneg_right
      (show (0.084-0.059*x)*(5.8+1.54*x) ≤ (0.084-0.059*x)*d by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        unfold x; linarith) (exp_pos (inc (d-5.8))).le
    linarith only [hi,hm.trans h₃]
  rw [div_le_iff₀ (by linarith : 0 < d),←mul_le_mul_iff_left₀ (exp_pos (inc (d-5.8)))]
  apply le_trans _ (init.trans hh)
  unfold rate
  rw [mul_assoc,mul_assoc,←exp_add]
  exact le_of_eq (by unfold inc; ring_nf)

#print axioms cross_cap
#print axioms rate_cap
end AppendixE.Fit
