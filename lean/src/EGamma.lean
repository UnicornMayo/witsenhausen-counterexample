import DForceSource
import BChecks
import Mathlib.Analysis.Real.Pi.Bounds

/-! Two quadratic supports suffice to bound the three midpoint densities.
We use the original Gaussian density in Appendix D. -/
noncomputable section
namespace AppendixE
open Real Set AppendixD.Force
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev γ := AppendixD.Force.gamma
theorem gamma_zero : 0.07978 ≤ γ 0 := by
  have h : √(2*π) ≤ 2.5068 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
  unfold γ gamma AppendixA.phi
  rw [zero_div,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,
    le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [h]

theorem gamma_ratio (a b : ℝ) :
    γ b = γ a * exp ((a^2-b^2)/50) := by
  unfold γ gamma AppendixA.phi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.exp_add,
    show -((a/5)^2)/2+(a^2-b^2)/50 = -((b/5)^2)/2 by ring]

theorem gamma_anti {x t : ℝ} (hx : |x| ≤ t) : γ t ≤ γ x := by
  have hu : 0 ≤ (t^2-x^2)/50 := by
    have hp := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hp
    linarith
  rw [gamma_ratio t x]
  exact le_mul_of_one_le_right (gamma_pos _).le (Real.one_le_exp_iff.mpr hu)

theorem gamma_sq {x t : ℝ} (hx : x^2 ≤ t^2) : γ t ≤ γ x := by
  rw [gamma_ratio t x]
  exact le_mul_of_one_le_right (gamma_pos _).le (Real.one_le_exp_iff.mpr (by linarith))

theorem gamma_test {t v : ℝ} (h : 0 ≤ AppendixB.Trial.P (t^2/50))
    (hh : v ≤ 0.07978*AppendixB.Trial.P (t^2/50)^8) : v ≤ γ t := by
  rw [gamma_ratio 0 t,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_div]
  exact hh.trans (mul_le_mul gamma_zero (AppendixB.Trial.exp_lower h)
    (by positivity) (gamma_pos _).le)

theorem gamma_support {a v x : ℝ} (h : 0 ≤ v) (hv : v ≤ γ a) :
    v*(1+(a^2-x^2)/50) ≤ γ x := by
  rw [gamma_ratio a x]
  exact (mul_le_mul_of_nonneg_left (show 1+(a^2-x^2)/50 ≤ exp ((a^2-x^2)/50) by
      rw [add_comm]; exact Real.add_one_le_exp _) h).trans
      (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)

theorem at_left : 0.06420 ≤ γ 3.295 := by
  apply gamma_test <;> norm_num [AppendixB.Trial.P]
theorem at_lower : 0.06475 ≤ γ 3.23 := by
  apply gamma_test <;> norm_num [AppendixB.Trial.P]
theorem at_right : 0.02910 ≤ γ 7.10 := by
  apply gamma_test <;> norm_num [AppendixB.Trial.P]
theorem at_third : 0.00798 ≤ γ 10.72 := by
  apply gamma_test <;> norm_num [AppendixB.Trial.P]
theorem at_incident : 0.02436 ≤ γ 7.70 := by
  apply gamma_test <;> norm_num [AppendixB.Trial.P]

/-- Concave quadratic lower envelopes. No second derivative bounds. -/
theorem triple_density {b c : ℝ} (hb : b ∈ Icc 0 3.75) (hc : c ∈ Icc 3.23 3.295) :
    0.138 < γ (3.35+b) + γ (c-b) + γ (10.09-b) := by
  have hmid : (c-b)^2 ≤ 3.295^2 - 6.46*b + b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc.1) hb.1,
      pow_le_pow_left₀ (by linarith [hc.1] : 0 ≤ c) hc.2 2]
  rcases le_total b 1.4 with h|h
  · have h₁ := gamma_support (x:=3.35+b) (a:=3.35) (v:=0.06374) (by norm_num)
      (by apply gamma_test <;> norm_num [AppendixB.Trial.P])
    have h₂ := gamma_support (x:=c-b) (a:=3.26) (v:=0.06450) (by norm_num)
      (by apply gamma_test <;> norm_num [AppendixB.Trial.P])
    have h₃ := gamma_support (x:=10.09-b) (a:=10.09) (v:=0.01039) (by norm_num)
      (by apply gamma_test <;> norm_num [AppendixB.Trial.P])
    linarith only [h₁,h₂,h₃,hmid,hb.1,mul_nonneg hb.1 (sub_nonneg.mpr h)]
  · have h₁ := gamma_support (x:=3.35+b) (a:=5.85) (v:=0.04023) (by norm_num)
      (by apply gamma_test <;> norm_num [AppendixB.Trial.P])
    have h₂ := gamma_support (x:=c-b) (a:=0.76) (v:=0.07886) (by norm_num)
      (by apply gamma_test <;> norm_num [AppendixB.Trial.P])
    have h₃ := gamma_support (x:=10.09-b) (a:=7.59) (v:=0.02520) (by norm_num)
      (by apply gamma_test <;> norm_num [AppendixB.Trial.P])
    linarith only [h₁,h₂,h₃,hmid,h,hb.2,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb.2)]

#print axioms triple_density
end AppendixE
