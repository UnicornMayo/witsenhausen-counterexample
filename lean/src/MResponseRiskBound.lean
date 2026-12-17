import MStrictKernelBound

/-! Gaussian estimates for Corollary 3.4. The lower bound uses only the
mass retained in a fixed bounded interval. The upper bounds are uniform
over compact ranges of the actions. -/
noncomputable section
namespace MainPaper.Response
open MeasureTheory Set Real AppendixA AppendixD.Bayes AppendixF MainPaper.Strict
set_option maxHeartbeats 1400000

theorem density_interval (μ : Measure ℝ) [IsFiniteMeasure μ] {M m : ℝ}
    (hm : m ≤ μ.real (Icc (-M) M)) (y : ℝ) :
    (phi 0 * exp (-5*M^2) * m) * exp (-(9/16)*y^2) ≤ Mix.p μ y := by
  let C := phi 0 * exp (-5*M^2) * exp (-(9/16)*y^2)
  have hc : 0 < C := mul_pos (mul_pos (phi_pos _) (exp_pos _)) (exp_pos _)
  have hi := lk_int (ν:=μ) measurable_id y
  have hbound : ∀ᵐ x ∂μ.restrict (Icc (-M) M), C ≤ lk id y x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx₂ := sq_le_sq' hx.1 hx.2
    change phi 0 * exp (-5*M^2) * exp (-(9/16)*y^2) ≤ phi (y-x)
    rw [phi_shift (y-x), mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (phi_pos _).le
    rw [exp_le_exp]
    linarith only [hx₂, sq_nonneg (y + 8*x), sq_nonneg x]
  calc
    _ = C*m := by unfold C; ring
    _ ≤ C * μ.real (Icc (-M) M) := mul_le_mul_of_nonneg_left hm hc.le
    _ = ∫ _ in Icc (-M) M, C ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Icc (-M) M, lk id y x ∂μ := integral_mono_ae (integrable_const _) hi.restrict hbound
    _ ≤ Mix.p μ y := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun x => (lk_pos id y x).le) hi

theorem phi_upper {M s : ℝ} (hs : |s| ≤ M) (y : ℝ) :
    phi (y-s) ≤ (phi 0 * exp (4*M^2)) * exp (-(7/16)*y^2) := by
  rw [phi_shift (y-s), mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (phi_pos _).le
  rw [exp_le_exp]
  have hs₂ := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  linarith only [sq_nonneg (y-8*s), hs₂, sq_nonneg s]

theorem kernel_upper {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : μ ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ M → ∀ y, |K μ s y| ≤ C * exp (-(3/8)*y^2) := by
  obtain ⟨G,hG,hg⟩ := (Mix.estimator hp).growth
  let D := M+G+1
  have hD : 0 < D := by unfold D; positivity
  have hc := phi_pos 0
  refine ⟨D*32*(phi 0 * exp (4*M^2)), by positivity, fun s hs y => ?_⟩
  have h₁ : |s - Mix.g μ y| ≤ D * (1+|y|) := by
    unfold D
    linarith only [abs_sub s (Mix.g μ y), hs, hg y, mul_nonneg hM (abs_nonneg y), abs_nonneg y]
  have h₂ : 1 + |y| ≤ 32 * exp (y^2/16) := by
    linarith only [add_one_le_exp (y^2/16), sq_nonneg (1-|y|), sq_abs y, sq_nonneg y]
  rw [K, abs_mul, abs_of_pos (phi_pos _)]
  apply le_trans (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left h₂ hD.le))
    (phi_upper hs y) (phi_pos _).le (by positivity))
  have he : exp (-(3/8)*y^2) = exp (y^2/16) * exp (-(7/16)*y^2) := by
    rw [← exp_add]; ring_nf
  rw [he]
  exact le_of_eq (by ring)

#print axioms density_interval
#print axioms phi_upper
#print axioms kernel_upper
end MainPaper.Response
