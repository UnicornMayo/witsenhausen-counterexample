import MScalarRank
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A single measurable split approximates any prescribed fraction of a
vector integral. First split each nonzero simple-function level by its
conditional rank. Then control both integrals by the same L¹ error. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory ProbabilityTheory Set MainPaper.Scalar
open scoped ENNReal
set_option maxHeartbeats 1200000

variable {a : ℝ}

lemma split_volume (ha : 0 ≤ a) (hb : a ≤ 1) {S : Set ℝ}
    (hs : MeasurableSet S) (hf : volume S ≠ ∞) :
    ∃ T ⊆ S, MeasurableSet T ∧ volume.real T = a * volume.real S := by
  by_cases h : volume S = 0
  · exact ⟨∅,empty_subset _,MeasurableSet.empty,by simp [Measure.real,h]⟩
  let μ := ProbabilityTheory.cond volume S
  let _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite h hf
  let _ : NullSingletonClass μ := ⟨fun x => cond_absolutelyContinuous (measure_singleton x)⟩
  let U := rank μ ⁻¹' Ioo 0 a
  have hu : MeasurableSet U := (rank_meas μ) measurableSet_Ioo
  have hv : μ U = ENNReal.ofReal a := by
    have hs' : Ioo 0 a ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_le hb⟩
    unfold U
    rw [← Measure.map_apply (rank_meas μ) measurableSet_Ioo,rank_uniform,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs', Real.volume_Ioo,sub_zero]
  refine ⟨S ∩ U,inter_subset_left,hs.inter hu,?_⟩
  have he : μ U * volume S = volume (S ∩ U) := cond_mul_eq_inter' hs hf U
  rw [Measure.real,← he,hv,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma split_simple (ha : 0 ≤ a) (hb : a ≤ 1) (g : SimpleFunc ℝ E)
    (hi : Integrable g) :
    ∃ T : Set ℝ, MeasurableSet T ∧ (∫ x in T, g x) = a • (∫ x, g x) := by
  classical
  have h (y : E) : ∃ U ⊆ g ⁻¹' {y}, MeasurableSet U ∧
      (y ≠ 0 → volume.real U = a * volume.real (g ⁻¹' {y})) := by
    by_cases hy : y = 0
    · exact ⟨∅,empty_subset _,MeasurableSet.empty,fun h' => (h' hy).elim⟩
    obtain ⟨U,hs,hu,he⟩ := split_volume ha hb (g.measurableSet_fiber y)
      (g.measure_preimage_lt_top_of_integrable hi hy).ne
    exact ⟨U,hs,hu,fun _ => he⟩
  choose U hs hu he using h
  let T := ⋃ y ∈ (g.range : Set E), U y
  have ht : MeasurableSet T := MeasurableSet.biUnion g.range.countable_toSet fun y _ => hu y
  refine ⟨T,ht,?_⟩
  rw [g.integral_eq_sum (hi.restrict (s:=T)),g.integral_eq_sum hi,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hy0 : y = 0
  · simp [hy0]
  have hit : (g ⁻¹' {y}) ∩ T = U y := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp hx'
      have hxy : g x = y := hx
      have hxz : g x = z := hs z hz
      exact hxz.symm.trans hxy ▸ hz
    exact fun hx => ⟨hs y hx,mem_iUnion₂.mpr ⟨y,hy,hx⟩⟩
  have hh : (volume.restrict T).real (g ⁻¹' {y}) = volume.real (U y) := by
    rw [Measure.real,Measure.restrict_apply (g.measurableSet_fiber y),hit]
    rfl
  rw [hh,he _ hy0,mul_smul]

/-- One subset controls every coordinate of a vector integral simultaneously. -/
theorem split_integral (ha : 0 ≤ a) (hb : a ≤ 1) {f : ℝ → E} (hi : Integrable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set ℝ, MeasurableSet T ∧ dist (a • (∫ x, f x)) (∫ x in T, f x) < ε := by
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨g,hg,hm⟩ := (memLp_one_iff_integrable.mpr hi).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr he).ne'
  have hj := memLp_one_iff_integrable.mp hm
  have hk : Integrable (fun x => f x - g x) := hi.sub hj
  have hn : (∫ x, ‖f x - g x‖) < ε/2 := by
    rw [integral_norm_eq_lintegral_enorm hk.aestronglyMeasurable]
    rw [eLpNorm_one_eq_lintegral_enorm] at hg
    simpa only [ENNReal.toReal_ofReal he.le, Pi.sub_apply] using
      (ENNReal.toReal_lt_toReal (ne_top_of_lt hg) ENNReal.ofReal_ne_top).mpr hg
  obtain ⟨T,ht,heq⟩ := split_simple ha hb g hj
  have hd : dist (a • (∫ x, f x)) (a • (∫ x, g x)) < ε/2 := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ha]
    refine lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg hb) ?_
    rw [dist_eq_norm,← integral_sub hi hj]
    exact (norm_integral_le_integral_norm _).trans_lt hn
  have hd' : dist (a • (∫ x, g x)) (∫ x in T, f x) < ε/2 := by
    rw [← heq,dist_comm,dist_eq_norm,← integral_sub (hi.restrict (s:=T)) hj.restrict]
    exact (norm_integral_le_integral_norm _).trans_lt
      ((setIntegral_le_integral hk.norm (ae_of_all _ fun _ => norm_nonneg _)).trans_lt hn)
  exact ⟨T,ht,(dist_triangle _ _ _).trans_lt ((add_lt_add hd hd').trans_eq (add_halves ε))⟩

end MainPaper.Gaussian
