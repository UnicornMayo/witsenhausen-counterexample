import MResponseRiskBound

/-! Refitted risk difference under the integral. The bounds separate
the linear and quadratic terms before taking the perturbation limit. -/
noncomputable section
namespace MainPaper.Response
open MeasureTheory Real AppendixA AppendixD AppendixF MainPaper.Strict
set_option maxHeartbeats 1600000

def quotient (μ : ℝ → Measure ℝ) (ε y : ℝ) :=
  (Mix.g (μ ε) y - Mix.g (μ 0) y) / ε

def riskRow (μ : ℝ → Measure ℝ) (ε t y : ℝ) :=
  -2 * K (μ 0) t y * quotient μ ε y + ε * (quotient μ ε y)^2 * phi (y-t)

theorem quotient_bound {μ : ℝ → Measure ℝ} {c C ε y : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hl : c * exp (-(9/16)*y^2) ≤ Mix.p (μ ε) y)
    (hu : |(Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε| ≤ C * exp (-(3/8)*y^2)) :
    |quotient μ ε y| ≤ C/c * exp ((3/16)*y^2) := by
  have hp := (mul_pos hc (exp_pos _)).trans_le hl
  rw [mul_div_assoc, abs_mul, abs_of_pos hp] at hu
  apply le_of_mul_le_mul_left _ hp
  refine hu.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ C/c * exp ((3/16)*y^2))))
  rw [mul_mul_mul_comm c, mul_div_cancel₀ _ hc.ne', ← exp_add]
  ring_nf

private theorem bound_numeric {C B D ε q z r y : ℝ}
    (hC : 0 < C) (hB : 0 < B) (he : |ε| ≤ 1)
    (hq : |q| ≤ C * exp ((3/16)*y^2)) (hz : |z| ≤ B * exp (-(3/8)*y^2))
    (hr : |r| ≤ D * exp (-(7/16)*y^2)) :
    ‖-2 * z * q + ε * q^2 * r‖ ≤ (2*B*C + C^2*D) * exp (-(1/16)*y^2) := by
  rw [Real.norm_eq_abs, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)) hq
      (abs_nonneg _) (by positivity))
    rw [← mul_assoc 2 B, mul_mul_mul_comm (2*B), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [sq_nonneg y]))
      (by positivity)
  rw [abs_mul, abs_mul, abs_pow]
  apply le_trans (mul_le_mul (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) hq 2)
    (sq_nonneg _) zero_le_one) hr (abs_nonneg _) (by positivity))
  rw [one_mul, mul_pow, mul_mul_mul_comm, sq (exp _), ← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)

theorem riskRow_bound {μ : ℝ → Measure ℝ} {c C B M ε t y : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (he : |ε| ≤ 1) (ht : |t| ≤ M)
    (hl : c * exp (-(9/16)*y^2) ≤ Mix.p (μ ε) y)
    (hu : |(Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε| ≤ C * exp (-(3/8)*y^2))
    (hk : |K (μ 0) t y| ≤ B * exp (-(3/8)*y^2)) :
    ‖riskRow μ ε t y‖ ≤
      (2*B*(C/c) + (C/c)^2*(phi 0 * exp (4*M^2))) * exp (-(1/16)*y^2) := by
  apply bound_numeric (div_pos hC hc) hB he
    (quotient_bound hc hC hl hu) hk
  rw [abs_of_pos (phi_pos _)]
  exact phi_upper ht y

variable {μ : ℝ → Measure ℝ} [∀ ε, IsFiniteMeasure (μ ε)]

theorem riskRow_meas (μ : ℝ → Measure ℝ) [∀ ε, IsFiniteMeasure (μ ε)] (ε t : ℝ) :
    Measurable (riskRow μ ε t) := by
  have hm := MainPaper.Ordered.g_meas (μ 0)
  have ht := MainPaper.Ordered.g_meas (μ ε)
  unfold riskRow quotient K phi
  fun_prop

private theorem risk_shift_int {g : ℝ → ℝ} (hg : Estimator g) (s : ℝ) :
    Integrable (fun y => Overlap.square id g (s,y)) volume := by
  simp_rw [Overlap.square_section]
  exact (hg.int_risk s).comp_sub_right _

theorem riskRow_eq (hne : ∀ ε, μ ε ≠ 0) {ε : ℝ} (he : ε ≠ 0) (t : ℝ) :
    (risk (Mix.g (μ ε)) t - risk (Mix.g (μ 0)) t) / ε = ∫ y, riskRow μ ε t y := by
  have hh (a : ℝ) : risk (Mix.g (μ a)) t = ∫ y, Overlap.square id (Mix.g (μ a)) (t,y) :=
    (Overlap.square_average id _ _).symm
  rw [hh ε, hh 0, ← integral_sub (risk_shift_int (Mix.estimator (hne ε)) t)
    (risk_shift_int (Mix.estimator (hne 0)) t), ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [Overlap.square, Bayes.lk, id_eq, riskRow, quotient, K]
  field_simp
  ring

#print axioms quotient_bound
#print axioms riskRow_bound
#print axioms riskRow_meas
#print axioms riskRow_eq
end MainPaper.Response
