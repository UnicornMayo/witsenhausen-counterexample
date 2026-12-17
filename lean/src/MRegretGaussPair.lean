import MRegretBase

/-! Density of the benchmark initial state. A pair of locations at least two
standard deviations apart contributes at most twice the one-standard-deviation
density, at every translate. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Real ProbabilityTheory AppendixD.Bayes AppendixD.Force AppendixE
set_option maxHeartbeats 2000000

theorem gamma_density :
    source = volume.withDensity (fun x => ENNReal.ofReal (gamma x)) := by
  unfold source
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  congr 1
  funext x
  rw [gaussianPDF,gamma_pdf]

theorem gamma_meas : Measurable gamma := by
  unfold gamma AppendixA.phi
  fun_prop

theorem gamma_peak (x : ℝ) : gamma x ≤ gamma 0 :=
  gamma_sq (by simpa using sq_nonneg x)

theorem gamma_peak_lt : gamma 0 < 0.07979 := by
  have hb : 2.50658 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [pi_gt_d4])
  unfold gamma AppendixA.phi
  rw [zero_div,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,
    div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)]
  linarith only [hb]

theorem gamma_4 : 4*gamma 0 * exp (-1/2) < 0.194 := by
  have hb : exp (-1/2) ≤ 0.607 := by
    rw [neg_div,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left gamma_peak_lt.le (by norm_num : (0:ℝ) ≤ 4))
    hb (exp_pos _).le (by norm_num)
  exact h.trans_lt (by norm_num)

theorem gamma_two (u : ℝ) :
    gamma (5*u-5) + gamma (5*u+5) ≤ 2 * gamma 0 * exp (-1/2) := by
  have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq u)
    (show 0 ≤ 2 * gamma 0 * exp (-1/2-u^2/2) from
      mul_nonneg (mul_nonneg (by norm_num) (gamma_pos _).le) (exp_pos _).le)
  rw [Real.cosh_eq,mul_div_assoc',mul_add] at h
  change γ (5*u-5) + γ (5*u+5) ≤ _
  rw [gamma_ratio 0 (5*u-5),gamma_ratio 0 (5*u+5)]
  have h₁ : (0^2-(5*u-5)^2)/50 = -1/2-u^2/2+u := by ring
  have h₂ : (0^2-(5*u+5)^2)/50 = -1/2-u^2/2+ -u := by ring
  rw [h₁,h₂,exp_add,exp_add]
  rw [mul_assoc (2*gamma 0) _ (exp (u^2/2)),← exp_add,
    show -1/2-u^2/2+u^2/2 = (-1:ℝ)/2 by ring] at h
  linarith only [h]

theorem gamma_pair {x y : ℝ} (h : 10 ≤ y-x) :
    gamma x + gamma y ≤ 2 * gamma 0 * exp (-1/2) := by
  have hd : 0 < y-x := by linarith only [h]
  let c := 10/(y-x)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one hd).mpr h
  have hm (z : ℝ) : gamma z ≤ gamma (c*z) := by
    apply gamma_sq
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc hc')
  have he : c*y-c*x = 10 := by rw [← mul_sub]; exact div_mul_cancel₀ _ hd.ne'
  have hg := gamma_two ((c*x+5)/5)
  rw [show 5*((c*x+5)/5)-5 = c*x by ring,
      show 5*((c*x+5)/5)+5 = c*y by linarith only [he]] at hg
  exact (add_le_add (hm x) (hm y)).trans hg

#print axioms gamma_density
#print axioms gamma_pair
end MainPaper.Cross
