import ARisk
import MScalarRank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Conditional ranks in the scalar comparison. A nondecreasing real function
with atomless image law recovers its argument almost everywhere. This covers
a conditional distribution function with gaps in its support. -/
noncomputable section
namespace MainPaper.Scalar
open MeasureTheory Set

/-- A measurable inverse up to a null set. The extended supremum handles
empty or unbounded level sets outside the range of the given map. -/
theorem inverse_ae {μ : Measure ℝ} {F : ℝ → ℝ} (hF : Monotone F)
    (hatom : ∀ t : ℝ, (μ.map F) {t} = 0) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧ ∀ᵐ x ∂μ, Q (F x) = x := by
  let cut (u : ℝ) : Set EReal := {v | ∃ y : ℝ, F y ≤ u ∧ (y : EReal) = v}
  have hmono : Monotone (fun u => sSup (cut u)) := by
    intro u v huv
    apply sSup_le_sSup
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy.trans huv,rfl⟩
  refine ⟨fun u => (sSup (cut u)).toReal, hmono.measurable.ereal_toReal, ?_⟩
  have hne : ∀ᵐ x ∂μ, ∀ q : ℚ, F x ≠ F q := by
    refine ae_all_iff.mpr fun q => ?_
    apply ae_of_ae_map (p := fun t => t ≠ F q) hF.measurable.aemeasurable
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using hatom (F q)
  filter_upwards [hne] with x hx
  have hmax : IsGreatest (cut (F x)) (x : EReal) := by
    refine ⟨⟨x, le_rfl, rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    apply EReal.coe_le_coe
    by_contra! hxy
    obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hxy
    exact hx q (le_antisymm (hF hxq.le) ((hF hqy.le).trans hy))
  exact congrArg EReal.toReal hmax.csSup_eq |>.trans (EReal.toReal_coe x)

/-- Extract a centered Lᵖ function of a monotone statistic. -/
theorem centered_of_map {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : Monotone F) (hmap : μ.map F = ν)
    (hatom : ∀ t : ℝ, ν {t} = 0) {S : ℝ → ℝ} (hS : Measurable S)
    {p : ENNReal} (hp : 1 ≤ p) (hₚ : MemLp S p μ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemLp f p ν ∧ (∫ u, f u ∂ν) = 0 ∧
      ∀ᵐ x ∂μ, S x = (∫ t, S t ∂μ) + f (F x) := by
  subst ν
  obtain ⟨Q,hQ,hQF⟩ := inverse_ae hF hatom
  let m := ∫ t, S t ∂μ
  let f := fun u => S (Q u) - m
  have hf : Measurable f := (hS.comp hQ).sub measurable_const
  have he : (fun x => f (F x)) =ᵐ[μ] fun x => S x - m := by
    filter_upwards [hQF] with x hx
    simp only [f, hx]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · apply (memLp_map_measure_iff hf.aestronglyMeasurable hF.measurable.aemeasurable).mpr
    exact (hₚ.sub (memLp_const m)).ae_eq he.symm
  · rw [integral_map hF.measurable.aemeasurable hf.aestronglyMeasurable, integral_congr_ae he,
      integral_sub (hₚ.integrable hp) (integrable_const m)]
    simp [m]
  · filter_upwards [he] with x hx
    exact (add_sub_cancel _ _).symm.trans (congrArg (m + ·) hx.symm)


/-- Center the sender policy on a conditional state law, using equal ranks. -/
theorem rank_representation (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {S : ℝ → ℝ} (hS : Measurable S) (h₂ : MemLp S 2 μ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∫ u in Ioo (0 : ℝ) 1, f u) = 0 ∧
      ∀ᵐ x ∂μ, S x = (∫ t, S t ∂μ) + f (rank μ x) :=
  centered_of_map (rank_mono μ) (rank_uniform μ) (fun t => measure_singleton t) hS (by norm_num) h₂

/-- The conditional mean decomposition already works with only a first moment. -/
theorem rank_representation_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {S : ℝ → ℝ} (hS : Measurable S) (hi : Integrable S μ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∫ u in Ioo (0 : ℝ) 1, f u) = 0 ∧
      ∀ᵐ x ∂μ, S x = (∫ t, S t ∂μ) + f (rank μ x) := by
  simpa only [memLp_one_iff_integrable] using
    centered_of_map (rank_mono μ) (rank_uniform μ) (fun t => measure_singleton t)
      hS le_rfl (memLp_one_iff_integrable.mpr hi)

#print axioms inverse_ae
#print axioms centered_of_map
#print axioms rank_representation
#print axioms rank_representation_integrable
end MainPaper.Scalar
