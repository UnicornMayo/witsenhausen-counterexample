import DSlopeLaw
noncomputable section
namespace AppendixD.Bayes
open MeasureTheory Set ProbabilityTheory Real

def stateVar (L U : ℝ) := ∫ x, (x - (∫ v, v ∂group L U))^2 ∂group L U
theorem group_positive {L U : ℝ} (h : L < U) : source (Icc L U) ≠ 0 := by
  intro he
  have hx : volume (Icc L U) = 0 := gaussianReal_absolutelyContinuous' 0 (by norm_num) he
  rw [Real.volume_Icc] at hx
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hx
theorem group_prob {L U : ℝ} (h : L < U) : IsProbabilityMeasure (group L U) :=
  cond_isProbabilityMeasure (group_positive h)
theorem group_mem (L U : ℝ) : ∀ᵐ x ∂group L U, x ∈ Icc L U :=
  ae_cond_mem measurableSet_Icc
theorem group_interior (L U : ℝ) : ∀ᵐ x ∂group L U, x ∈ Ioo L U := by
  have ha : group L U ≪ source := cond_absolutelyContinuous
  have hb : source ≪ volume := gaussianReal_absolutelyContinuous 0 (by norm_num)
  have hc : Ioo L U =ᵐ[group L U] Icc L U := (ha.trans hb).ae_le Ioo_ae_eq_Icc
  filter_upwards [group_mem L U,hc] with x hx he
  exact Eq.mpr he hx
end AppendixD.Bayes
