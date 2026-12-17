import EEndHeatValid
import AFinishExp
import ATailCut
import Mathlib.Analysis.Real.Pi.Bounds

/-! The outgoing cubic coefficient admits a short upper bound by
piecewise exponential majorization, without Gaussian quadrature. -/
noncomputable section
namespace AppendixE.End.Heat
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 1500000

variable {d L : ℝ}

theorem phi_tangent (y x : ℝ) : phi y ≤ 0.41*exp (-x^2/2-x*(y-x)) := by
  have h : 1 ≤ 0.41*√(2*π) := by
    have hb : 2.44 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [pi_gt_three])
    linarith
  unfold phi
  rw [div_le_iff₀ (by positivity),mul_right_comm]
  apply le_trans (b:=1*exp (-x^2/2-x*(y-x)))
  · rw [one_mul]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x-y)])
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem w_upper (d L c : ℝ) (hc : d*(c-d/2) = L) (v : ℝ) :
    w d L (c+v) ≤ 0.41*exp (-d^2/8-L/2)*exp (-(d/2)*v) ∧
    w d L (c+-v) ≤ 0.41*exp (-d^2/8-L/2)*exp (-(d/2)*v) := by
  rw [mul_assoc,←exp_add]
  constructor
  · have h : w d L (c+v) ≤ phi (c+v) :=
      div_le_self (phi_pos _).le (le_add_of_nonneg_right (exp_pos _).le)
    apply (h.trans (phi_tangent (c+v) (d/2))).trans_eq
    rw [←hc]; ring_nf
  have h : w d L (c+-v) ≤ phi (c+-v)/ratio d L (c+-v) := by
    exact div_le_div_of_nonneg_left (phi_pos _).le (exp_pos _) (le_add_of_nonneg_left zero_le_one)
  apply (h.trans (div_le_div_of_nonneg_right (phi_tangent (c+-v) (d/2)) (exp_pos _).le)).trans_eq
  rw [ratio,mul_div_assoc,←exp_sub,←hc]
  ring_nf

theorem upper_estimate (hd : 7 ≤ d) (L : ℝ) :
    beta d L ≤ 1.64*d^4/54*exp (-d^2/8-L/2) := by
  have hp : 0 < d := by linarith
  let c := d/2+L/d
  have hc : d*(c-d/2) = L := by unfold c; field_simp; ring
  let f (y : ℝ) := p₃ d y * w d L y
  let b := d^4/9 * (0.41*exp (-d^2/8-L/2))
  have hh : -(d/2) < 0 := by linarith
  have hi := (int₃ d L).comp_add_left c
  have he : IntegrableOn (fun v => b * exp (-(d/2)*v)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi hh 0).const_mul _
  have hm : ∀ v : ℝ, f (c+v) ≤ b*exp (-(d/2)*v) ∧ f (c+-v) ≤ b*exp (-(d/2)*v) := by
    intro v
    unfold f b
    rw [mul_assoc (d^4/9)]
    exact ⟨mul_le_mul (upper_three (by linarith) _) (w_upper _ _ _ hc v).1 (wpos _ _ _).le (by positivity),
      mul_le_mul (upper_three (by linarith) _) (w_upper _ _ _ hc v).2 (wpos _ _ _).le (by positivity)⟩
  have h₁ := setIntegral_mono hi.integrableOn he (fun v => (hm v).1)
  have h₂ := setIntegral_mono hi.comp_neg.integrableOn he (fun v => (hm v).2)
  rw [integral_comp_neg_Ioi 0 (fun v => p₃ d (c+v)*w d L (c+v)),neg_zero,
    ←compl_Ioi] at h₂
  have hs := add_le_add h₁ h₂
  rw [integral_add_compl measurableSet_Ioi hi,integral_add_left_eq_self
    (fun v => p₃ d v*w d L v),integral_const_mul,integral_exp_mul_Ioi hh 0] at hs
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ d/6))
  unfold b
  rw [mul_zero,exp_zero]
  field_simp
  exact le_of_eq (by ring)

theorem beta_upper (hd : 7 ≤ d) (hl : 3.50 ≤ L) : beta d L ≤ 0.03 := by
  have h : d^2 ≤ 49*exp ((d^2-49)/16) := by
    nlinarith only [hd,add_one_le_exp ((d^2-49)/16),sq_nonneg (d-7)]
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [←pow_mul,mul_pow,←exp_nat_mul,show 2*2=4 by norm_num] at hh
  have hu : exp (-7.875) ≤ 0.0004 := by
    apply Finish.exp_upper <;> norm_num [Finish.trial]
  have hm := exp_le_exp.mpr (show (↑(2:ℕ):ℝ)*((d^2-49)/16)+(-d^2/8-L/2) ≤ -7.875 by
    push_cast; linarith)
  have hj := mul_le_mul_of_nonneg_right hh (exp_pos (-d^2/8-L/2)).le
  rw [mul_assoc,←exp_add] at hj
  apply (upper_estimate hd L).trans
  linarith only [hj,hm,hu]

#print axioms beta_upper
end AppendixE.End.Heat
