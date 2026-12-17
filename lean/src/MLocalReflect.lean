import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Reflection of signed interval integrals for a symmetric nonatomic state law. -/
namespace MainPaper.Local

open MeasureTheory Set

private theorem preimage_reflect (p q : ℝ) :
    (fun x : ℝ ↦ -x) ⁻¹' Ioc (-q) (-p) = Ico p q := by
  ext x
  simp only [mem_preimage, mem_Ioc, neg_lt_neg_iff, neg_le_neg_iff, mem_Ico, and_comm]

variable {G : Measure ℝ} [NullSingletonClass G] (hs : G.map (fun x ↦ -x) = G)
include hs

theorem reflect (f : ℝ → ℝ) (p q : ℝ) :
    (∫ x in (-q)..(-p), f x ∂G) = ∫ x in p..q, f (-x) ∂G := by
  have he : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  conv_lhs => rw [← hs]
  simp only [intervalIntegral, he.setIntegral_map, preimage_reflect, integral_Ico_eq_integral_Ioc]

theorem reflect_int (f : ℝ → ℝ) (p q : ℝ) :
    IntervalIntegrable f G (-q) (-p) ↔ IntervalIntegrable (fun x ↦ f (-x)) G p q := by
  have he : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  conv_lhs => rw [← hs]
  simp only [IntervalIntegrable, he.integrableOn_map_iff, preimage_reflect]
  simp only [IntegrableOn, Measure.restrict_congr_set (μ := G) Ico_ae_eq_Ioc, Function.comp_def]

#print axioms MainPaper.Local.reflect
#print axioms MainPaper.Local.reflect_int

end MainPaper.Local
