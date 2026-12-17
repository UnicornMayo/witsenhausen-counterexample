import FMix
import ADeriv

/-! The refit formula for arbitrary nonzero finite action measures.
The second moment is only required for the law on which loss is evaluated. -/
noncomputable section
namespace AppendixF.Mix
open MeasureTheory AppendixA AppendixD AppendixD.Bayes Set Real
set_option maxHeartbeats 2400000

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem estimator (hm : μ ≠ 0) : Estimator (g μ) := by
  have : NeZero μ := ⟨hm⟩
  have : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := isProbabilityMeasureSMul
  suffices g μ = fit ((μ univ)⁻¹ • μ) id by rw [this]; exact fit_estimator measurable_id
  funext y
  have hc := inv_ne_zero (ENNReal.toReal_pos (mass hm).ne' (measure_lt_top μ univ).ne).ne'
  rw [fit,posterior_integral measurable_id]
  simp only [g,q,p,den,lk,id_eq,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    mul_div_mul_left _ _ hc]

theorem joint_risk {h : ℝ → ℝ} (hh : Estimator h)
    (h2 : Integrable (fun s => s^2) ν) : Overlap.joint ν id h := by
  apply Overlap.joint_of measurable_id hh.measurable
    (Filter.Eventually.of_forall (fun s => hh.int_risk s))
  obtain ⟨K,hK,hb⟩ := hh.growth
  let C := 3*(K+1)^2
  let M := ∫ y : ℝ, y^2 * phi y
  have hm : Measurable (risk h) :=
    (continuous_iff_continuousAt.mpr (fun x => (hh.risk_diff x).continuousAt)).measurable
  apply ((((integrable_const 1).add h2).const_mul C).add (integrable_const (C*M))).mono_nonneg
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (risk_nonneg _))
  refine Filter.Eventually.of_forall fun s => ?_
  change risk h s ≤ C*(1+s^2)+C*M
  have he (y : ℝ) : (err h s y)^2 ≤ C*(1+s^2+y^2) := by
    have ha : |err h s y| ≤ (K+1)*(1+|s|+|y|) := by
      unfold err
      linarith only [abs_sub (h (s+y)) s,hb (s+y),abs_nonneg y,
        mul_le_mul_of_nonneg_left (abs_add_le s y) hK]
    have ht : (1+|s|+|y|)^2 ≤ 3*(1+s^2+y^2) := by
      nlinarith only [sq_nonneg (1-|s|),sq_nonneg (1-|y|),sq_nonneg (|s|-|y|),
        sq_abs s,sq_abs y]
    have hx := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
    unfold C
    linarith only [hx,mul_le_mul_of_nonneg_left ht (sq_nonneg (K+1))]
  have hi := Tail.int_phi.const_mul (C*(1+s^2))
  have hj := (int_moment 2).const_mul C
  calc
    _ ≤ ∫ y, C*(1+s^2)*phi y+C*(y^2*phi y) := by
      apply integral_mono (hh.int_risk s) (hi.add hj)
      intro y
      change (err h s y)^2*phi y ≤ C*(1+s^2)*phi y+C*(y^2*phi y)
      linarith only [mul_le_mul_of_nonneg_right (he y) (phi_pos y).le]
    _ = _ := by
      rw [integral_add hi hj,integral_const_mul,integral_const_mul,phi_integral,mul_one]

theorem loss_change (hm : μ ≠ 0) (hn : ν ≠ 0) (h2 : Integrable (fun s => s^2) ν) :
    (Overlap.loss ν id (g μ) - Overlap.loss ν id (g ν)) =ᵐ[volume]
      (fun y => p μ y * (deriv (u μ ν) y)^2 / (1+u μ ν y)) := by
  have hj := joint_risk (estimator hn) h2
  unfold Overlap.joint at hj
  filter_upwards [hj.prod_left_ae] with y hy
  have hp := (ratio_pos hm hn y).ne'
  rw [Pi.sub_apply,(Overlap.change_estimator (mass hn) measurable_id hy (g μ)).2,
    ← g_eq,← show p ν y = den ν id y from rfl,(ratio_deriv hm hn y).deriv]
  have he : p μ y * (1+u μ ν y) = p ν y := by
    rw [u,add_sub_cancel,mul_div_cancel₀ _ (p_pos hm y).ne']
  field_simp
  rw [← he]
  ring

theorem refit_int (hm : μ ≠ 0) (hn : ν ≠ 0) (h2 : Integrable (fun s => s^2) ν) :
    Integrable (fun y => p μ y * (deriv (u μ ν) y)^2 / (1+u μ ν y)) volume := by
  have hi : Integrable (Overlap.loss ν id (g μ)) volume :=
    Integrable.integral_prod_right (joint_risk (estimator hm) h2)
  have hj : Integrable (Overlap.loss ν id (g ν)) volume :=
    Integrable.integral_prod_right (joint_risk (estimator hn) h2)
  exact (hi.sub hj).congr (loss_change hm hn h2)

theorem refit (hm : μ ≠ 0) (hn : ν ≠ 0) (h2 : Integrable (fun s => s^2) ν) :
    gain μ ν = ∫ y, p μ y * (deriv (u μ ν) y)^2 / (1+u μ ν y) := by
  have hi := joint_risk (estimator hm) h2
  have hj := joint_risk (estimator hn) h2
  have hi' : Integrable (Overlap.loss ν id (g μ)) volume := Integrable.integral_prod_right hi
  have hj' : Integrable (Overlap.loss ν id (g ν)) volume := Integrable.integral_prod_right hj
  rw [← integral_congr_ae (loss_change hm hn h2),integral_sub' hi' hj',← hi.fubini,← hj.fubini]
  rfl

#print axioms refit
end AppendixF.Mix
