import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Conditional rank on a single comparison interval, with its normalized state law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace MainPaper.Scalar

noncomputable def rank (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

theorem rank_apply (μ : Measure ℝ) (x : ℝ) : rank μ x = μ.real (Iic x) := rfl

theorem rank_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    rank μ = (cdf μ : ℝ → ℝ) := funext fun x ↦ (cdf_eq_real μ x).symm

theorem rank_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (rank μ) := by
  rw [rank_eq_cdf μ]
  exact (monotone_cdf μ).measurable

theorem rank_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (rank μ) := by
  rw [rank_eq_cdf μ]
  exact monotone_cdf μ

theorem rank_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (rank μ) := by
  rw [rank_eq_cdf μ, continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf μ, measure_singleton] at h
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))


/-- The conditional rank is uniform. No strict increase of the CDF is needed:
a nonempty sublevel below one ends at its *last* point. -/
theorem rank_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (rank μ) = volume.restrict (Ioo (0 : ℝ) 1) := by
  refine Measure.ext_of_Iic _ _ (fun t ↦ ?_)
  rw [Measure.map_apply (rank_meas μ) measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases ht : t < 1
  · have he : Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 t := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, hx.2.trans_lt ht⟩⟩
    rw [he, Real.volume_Ioc, sub_zero]
    let s := rank μ ⁻¹' Iic t
    change μ s = _
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht)).exists
      have ha' : t < rank μ a := by rw [rank_eq_cdf]; exact ha
      have hb : BddAbove s := by
        refine ⟨a, fun x hx ↦ le_of_not_gt (fun hax ↦ ?_)⟩
        exact ha'.not_ge (((rank_mono μ) hax.le).trans hx)
      have hz : rank μ (sSup s) ≤ t :=
        (isClosed_Iic.preimage (rank_continuous μ)).csSup_mem hs hb
      have ht' : t ≤ rank μ (sSup s) := by
        apply ge_of_tendsto ((rank_continuous μ).continuousWithinAt
          (s := Ioi (sSup s)) (x := sSup s)).tendsto
        filter_upwards [eventually_mem_nhdsWithin] with x hx
        exact le_of_not_gt fun h ↦ (not_le.mpr hx) (le_csSup hb (show x ∈ s from h.le))
      have he' : s = Iic (sSup s) := by
        ext x
        exact ⟨fun h ↦ le_csSup hb h, fun h ↦ ((rank_mono μ) h).trans hz⟩
      rw [he', ← ofReal_cdf μ, ← rank_eq_cdf μ, hz.antisymm ht']
    · have ht' : t ≤ 0 := by
        apply ge_of_tendsto (tendsto_cdf_atBot μ)
        exact Eventually.of_forall fun x ↦ le_of_not_gt fun hx ↦
          hs ⟨x, show rank μ x ≤ t by rw [rank_eq_cdf]; exact hx.le⟩
      rw [not_nonempty_iff_eq_empty.mp hs, measure_empty, ENNReal.ofReal_eq_zero.mpr ht']
  · have h1 := le_of_not_gt ht
    have he : rank μ ⁻¹' Iic t = univ := by
      rw [rank_eq_cdf]
      exact eq_univ_of_forall fun x ↦ (cdf_le_one μ x).trans h1
    have he' : Iic t ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
      inter_eq_self_of_subset_right fun _ hx ↦ hx.2.le.trans h1
    rw [he, measure_univ, he', Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

#print axioms MainPaper.Scalar.rank_uniform

end MainPaper.Scalar
