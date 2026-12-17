import APairSeries
import AElement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace AppendixA.Pair
open Real
set_option maxHeartbeats 800000

theorem negExp25 : (0.08:ℝ) < exp (-2.5) := by
  have h1 : exp 5 < 156.25 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5
    norm_num at h
    linarith
  have h2 : exp 2.5 < 12.5 := by
    have e : exp 2.5 * exp 2.5 = exp 5 := by rw [← exp_add]; norm_num
    nlinarith
  rw [exp_neg, ← one_div,lt_div_iff₀ (exp_pos _)]
  linarith

theorem negExp175 : (0.16:ℝ) < exp (-1.75) := by
  have h1 : exp 1.75 * exp 0.25 < 7.4 := by
    rw [← exp_add, show (1.75:ℝ)+0.25 = 1+1 by norm_num,exp_add]
    linarith [mul_self_le_mul_self (exp_pos 1).le exp_one_lt_d9.le]
  rw [exp_neg, ← one_div,lt_div_iff₀ (exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 0.25) (exp_pos 1.75).le]

theorem M_pos {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < M t y := by
  have hl : 2.5 < log 16 := by
    rw [← exp_lt_exp, exp_log (by norm_num : 0 < (16:ℝ))]
    have h := negExp25
    rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos _)] at h
    linarith
  have he := log_le_sub_one_of_pos (show 0 < 16*t by positivity)
  rw [log_mul (by norm_num) ht.ne'] at he
  unfold M
  rw [show exp (5-y^2)/t^2 = exp (5-y^2 - (log t + log t)) by
    rw [exp_sub (5-y^2) (log t + log t),exp_add,exp_log ht,pow_two t]]
  linarith [add_one_le_exp (5-y^2-(log t+log t)),exp_pos (5-y^2-(log t+log t))]

theorem coeffScaled {t : ℝ} (ht : 0 < t) : t^2*(6.2-16*t) < 0.16 := by
  linarith only [mul_nonneg (sq_nonneg (t-31/120)) (show 0 ≤ 16*t+31/15 by linarith)]

theorem coeffGap {t : ℝ} (ht : 0 < t) : t^2*(5.7-4/7-16*t) < 0.08 := by
  linarith only [mul_nonneg (sq_nonneg (t-(5.7-4/7)/24))
    (show 0 ≤ 16*t+(5.7-4/7)/3 by linarith)]

#print axioms M_pos
end AppendixA.Pair
