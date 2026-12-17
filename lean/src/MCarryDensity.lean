import MCarryShift
import FBridge
import MBudgetSpace

/-! Rank transport multiplies the observation density by the conditional
mean of the weight. All posteriors here are on the original rank space. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory AppendixA AppendixD.Bayes AppendixF
set_option maxHeartbeats 1400000

variable {T : ℝ → ℝ}

theorem p_rank_eq (hT : Measurable T) (y : ℝ) : Mix.p (R.map T) y = den R T y := by
  rw [Mix.p, den, integral_map hT.aemeasurable (lk_meas measurable_id y).aestronglyMeasurable]
  rfl

namespace Shift

variable (D : Shift)

theorem weighted_p (hT : Measurable T) (y : ℝ) :
    Mix.p (R.map (T ∘ D.v.symm)) y = ∫ u, D.w u * phi (y - T u) ∂R := by
  rw [D.map_T hT, Mix.p, den,
    integral_map hT.aemeasurable (lk_meas measurable_id y).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul D.meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.nonneg _), smul_eq_mul, lk, id_eq]

theorem relative_p (hT : Measurable T) (y : ℝ) :
    Mix.p (R.map (T ∘ D.v.symm)) y =
      Mix.p (R.map T) y * ∫ u, D.w u ∂posterior R T y := by
  rw [D.weighted_p hT, p_rank_eq hT, posterior_integral hT y D.w,
    mul_div_cancel₀ _ (den_pos hT y).ne']
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem weight_int (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable D.w μ := by
  obtain ⟨C,hC⟩ := D.bounded
  exact (integrable_const C).mono_nonneg D.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall D.nonneg) (Filter.Eventually.of_forall hC)

theorem posterior_bounds (hT : Measurable T) (y c d : ℝ)
    (hw : ∀ u ∈ U, c ≤ D.w u ∧ D.w u ≤ d) :
    c ≤ ∫ u, D.w u ∂posterior R T y ∧ (∫ u, D.w u ∂posterior R T y) ≤ d := by
  have := post_prob (ν:=R) hT y
  have hU : ∀ᵐ u ∂posterior R T y, u ∈ U :=
    (posterior_ac R T y).ae_le (ae_restrict_mem U_meas)
  have hi := D.weight_int (posterior R T y)
  have h₁ := integral_mono_ae (integrable_const c) hi
    (hU.mono fun u hu => (hw u hu).1)
  have h₂ := integral_mono_ae hi (integrable_const d)
    (hU.mono fun u hu => (hw u hu).2)
  simpa only [integral_const, probReal_univ, one_smul] using And.intro h₁ h₂

theorem density_bounds (hT : Measurable T) (y c d : ℝ)
    (hw : ∀ u ∈ U, c ≤ D.w u ∧ D.w u ≤ d) :
    c * Mix.p (R.map T) y ≤ Mix.p (R.map (T ∘ D.v.symm)) y ∧
    Mix.p (R.map (T ∘ D.v.symm)) y ≤ d * Mix.p (R.map T) y := by
  obtain ⟨hl,hu⟩ := D.posterior_bounds hT y c d hw
  rw [D.relative_p hT, p_rank_eq hT, mul_comm (den R T y)]
  exact ⟨mul_le_mul_of_nonneg_right hl (den_pos hT y).le,
    mul_le_mul_of_nonneg_right hu (den_pos hT y).le⟩

#print axioms p_rank_eq
#print axioms weighted_p
#print axioms relative_p
#print axioms weight_int
#print axioms posterior_bounds
#print axioms density_bounds
end Shift
end MainPaper.Carry
