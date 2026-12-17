import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Stage values and observation noise

The comparison only needs integrability of the squared error at each action.
For Gaussian observations this follows from at most linear growth.  The state
law need not have a density, even when the observation noise does.
-/

open MeasureTheory ProbabilityTheory Set
namespace Bellman

/-- Minimize the control and estimation cost at a fixed state.
The local hypotheses below specify witnesses only where they are needed. -/
noncomputable def stage (a : ℝ) (e : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨅ s : ℝ, a * (x - s)^2 + e s

section Stage
variable {a : ℝ} {e : ℝ → ℝ} (ha : 0 ≤ a) (he : ∀ s, 0 ≤ e s)
include ha he

theorem stage_nonneg (x : ℝ) : 0 ≤ stage a e x :=
  le_ciInf fun s => add_nonneg (mul_nonneg ha (sq_nonneg _)) (he s)

theorem stage_le (x s : ℝ) : stage a e x ≤ a * (x-s)^2 + e s :=
  ciInf_le ⟨0, forall_mem_range.mpr fun t =>
    add_nonneg (mul_nonneg ha (sq_nonneg _)) (he t)⟩ s

/-- Taking the infimum over *all* real actions preserves upper semicontinuity. -/
theorem stage_usc : UpperSemicontinuous (stage a e) := by
  apply upperSemicontinuous_ciInf (f := fun s x : ℝ => a * (x-s)^2 + e s)
  · exact fun x => ⟨0, forall_mem_range.mpr fun t =>
      add_nonneg (mul_nonneg ha (sq_nonneg _)) (he t)⟩
  · exact fun s => Continuous.upperSemicontinuous (by fun_prop)

theorem stage_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hm : Integrable (fun x : ℝ => x^2) μ) : Integrable (stage a e) μ := by
  apply ((hm.const_mul a).add (integrable_const (e 0))).mono'
    (stage_usc ha he).measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (stage_nonneg ha he x)]
  simpa only [sub_zero, Pi.add_apply] using stage_le ha he x 0

/-- The interval in the paper can be replaced by any bounded measurable region.
No conditioning or renormalization of the state law is used. -/
theorem stage_integrableOn {μ : Measure ℝ} [IsFiniteMeasure μ]
    {I : Set ℝ} {l r : ℝ} (hI : I ⊆ Icc l r) :
    IntegrableOn (stage a e) I μ := by
  apply stage_integrable ha he
  exact (ContinuousOn.integrableOn_compact (μ := μ) (f := fun x : ℝ => x^2)
    isCompact_Icc (by fun_prop)).mono_set hI

end Stage

/-- A common estimator of at most linear growth. -/
structure LinearEstimator (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  growth : ∃ A B : ℝ, ∀ y, |g y| ≤ A + B * |y|

/-- Gaussian observation with unit variance at action s. -/
noncomputable def normalAt (s : ℝ) := gaussianPDFReal s 1

theorem LinearEstimator.gaussian_error {g : ℝ → ℝ} (hg : LinearEstimator g) (s : ℝ) :
    Integrable (fun y : ℝ => (g y - s)^2 * normalAt s y) := by
  obtain ⟨A, B, h⟩ := hg.growth
  have hid : MemLp id 2 (gaussianReal s 1) := memLp_id_gaussianReal' 2 (by simp)
  have hg2 : MemLp g 2 (gaussianReal s 1) := by
    apply ((memLp_const A).add (hid.norm.const_mul B)).mono'
      hg.measurable.aestronglyMeasurable
    filter_upwards with y
    simpa only [Pi.add_apply, id_eq, Real.norm_eq_abs] using h y
  have hint := (hg2.sub (memLp_const s)).integrable_sq
  rw [gaussianReal_of_var_ne_zero s one_ne_zero] at hint
  have hi := (integrable_withDensity_iff (measurable_gaussianPDF s 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hint
  simpa only [normalAt, toReal_gaussianPDF, Pi.sub_apply] using hi

end Bellman
