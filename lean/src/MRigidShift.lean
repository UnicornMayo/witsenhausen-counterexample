import FRefit
import EFitDirected

/-! The mean derivative of the fitted risk vanishes. Translating all
actions while fixing the receiver is equivalent to translating the
receiver in the opposite direction while fixing the action law. -/

noncomputable section
namespace MainPaper.Rigid
open MeasureTheory AppendixA AppendixD AppendixF
set_option maxHeartbeats 1500000

/-- A quadratic envelope, uniform over translations of size at most one. -/
private theorem slope_envelope {g : ℝ → ℝ} (hg : Estimator g) :
    ∃ C : ℝ, ∀ s t : ℝ, |t| ≤ 1 → ‖deriv (risk g) (s+t)‖ ≤ C*(1+s^2)+1 := by
  obtain ⟨K,hK,hg₂⟩ := hg.err_sq 0
  simp only [err, zero_add, sub_zero] at hg₂
  let w := fun y : ℝ => 2*phi y + 3*(y^2*phi y) + y^4*phi y
  have hw : Integrable w volume :=
    ((Tail.int_phi.const_mul 2).add ((int_moment 2).const_mul 3)).add (int_moment 4)
  refine ⟨(8*K+4)*(∫ y, w y), fun s t ht => ?_⟩
  let k := (8*K+4)*(1+s^2)
  have ht₂ : t^2 ≤ 1 := by simpa using sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  have he (y : ℝ) : err g (s+t) y ^ 2 ≤ k * (1+y^2) := by
    have hu : 1+(s+t+y)^2 ≤ 4*(1+s^2)*(1+y^2) := by
      linarith only [sq_nonneg (s-t), sq_nonneg (t-y), sq_nonneg (s-y), ht₂,
        sq_nonneg s, sq_nonneg y, sq_nonneg (s*y)]
    have hv : (s+t)^2 ≤ 2*(1+s^2)*(1+y^2) := by
      linarith only [sq_nonneg (s-t), ht₂, sq_nonneg y, sq_nonneg (s*y)]
    unfold err k
    linarith only [sq_nonneg (g (s+t+y)+(s+t)), hg₂ (s+t+y), mul_le_mul_of_nonneg_left hu hK, hv]
  rw [(hg.risk_diff _).deriv, AppendixA.slope]
  calc
    _ ≤ ∫ y, k * w y + phi y := by
      apply norm_integral_le_of_norm_le ((hw.const_mul k).add Tail.int_phi)
      refine .of_forall fun y => ?_
      rw [Real.norm_eq_abs, slopeAt, abs_mul, abs_of_pos (phi_pos _)]
      have hb : |y * err g (s+t) y^2 - 2 * err g (s+t) y| ≤ k*(2+3*y^2+y^4)+1 := by
        let e := err g (s+t) y
        have h₁ := mul_le_mul_of_nonneg_left (he y) (by positivity : 0 ≤ 2+y^2)
        apply abs_le.mpr
        constructor <;> linarith only [h₁, sq_nonneg (e-1), sq_nonneg (e+1),
          mul_nonneg (sq_nonneg (y-1/2)) (sq_nonneg e),
          mul_nonneg (sq_nonneg (y+1/2)) (sq_nonneg e), sq_nonneg e]
      change _ ≤ k*(2*phi y + 3*(y^2*phi y) + y^4*phi y) + phi y
      linarith only [mul_le_mul_of_nonneg_right hb (phi_pos y).le]
    _ = _ := by
      rw [integral_add (hw.const_mul k) Tail.int_phi, integral_const_mul, phi_integral]
      unfold k
      ring

/-- Differentiate the expected risk along a simultaneous translation of all actions. -/
theorem translated_risk_deriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hm : Integrable (fun x => x^2) μ) {g : ℝ → ℝ} (hg : Estimator g) :
    Integrable (deriv (risk g)) μ ∧
      HasDerivAt (fun t => ∫ s, risk g (s+t) ∂μ) (∫ s, deriv (risk g) s ∂μ) 0 := by
  obtain ⟨C,hC⟩ := slope_envelope hg
  have hbound : Integrable (fun s : ℝ => C*(1+s^2)+1) μ :=
    (((integrable_const 1).add hm).const_mul C).add (integrable_const 1)
  have hdiff : Differentiable ℝ (risk g) := fun s => (hg.risk_diff s).differentiableAt
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun s => risk g (s+t)) μ :=
    (hdiff.continuous.measurable.comp (measurable_id.add_const t)).aestronglyMeasurable
  have hi : Integrable (risk g) μ := (Mix.joint_risk hg hm).risk_int
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s : ℝ => risk g (s+t)) (F' := fun t s : ℝ => deriv (risk g) (s+t))
    (Metric.ball_mem_nhds (0:ℝ) zero_lt_one) (.of_forall hmeas) (by simpa using hi)
    (by simpa using (measurable_deriv (risk g)).aestronglyMeasurable (μ := μ))
    (.of_forall fun s t ht => hC s t (by simpa [Metric.mem_ball] using ht : |t| < 1).le)
    hbound (.of_forall fun s t _ => (hdiff (s+t)).hasDerivAt.comp_const_add s t)
  simpa only [add_zero] using hh

/-- Translating a fitted receiver cannot lower the integrated risk. -/
private theorem translation_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : Integrable (fun x => x^2) μ) :
    IsLocalMin (fun t => ∫ s, risk (Mix.g μ) (s+t) ∂μ) 0 := by
  have hp := IsProbabilityMeasure.ne_zero μ
  have hg := Mix.estimator hp
  have hi := Mix.joint_risk hg hm
  refine Filter.Eventually.of_forall fun t => ?_
  let H := AppendixE.Fit.shift (Mix.g μ) t
  have hj := Mix.joint_risk (AppendixE.Fit.shift_est hg t) hm
  have he (s : ℝ) : risk (Mix.g μ) (s+t) = risk H s := by
    simpa only [add_sub_cancel_right] using (AppendixE.Fit.shift_risk (Mix.g μ) t (s+t)).symm
  simp_rw [add_zero, he]
  change (∫ s, risk (Mix.g μ) (id s) ∂μ) ≤ ∫ s, risk H (id s) ∂μ
  rw [hi.fubini, hj.fubini]
  apply integral_mono_ae (Integrable.integral_prod_right hi) (Integrable.integral_prod_right hj)
  unfold Overlap.joint at hi
  filter_upwards [hi.prod_left_ae] with y hy
  change Overlap.loss μ id (Mix.g μ) y ≤ Overlap.loss μ id H y
  rw [(Overlap.change_estimator (Mix.mass hp) measurable_id hy H).2,
    ← Mix.g_eq, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Mix.p_pos hp y).le)

theorem translation_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : Integrable (fun x => x^2) μ) :
    Integrable (deriv (risk (Mix.g μ))) μ ∧ (∫ s, deriv (risk (Mix.g μ)) s ∂μ) = 0 := by
  obtain ⟨hi,hd⟩ := translated_risk_deriv hm (Mix.estimator (IsProbabilityMeasure.ne_zero μ))
  exact ⟨hi, (translation_min hm).hasDerivAt_eq_zero hd⟩

#print axioms translation_zero
end MainPaper.Rigid
