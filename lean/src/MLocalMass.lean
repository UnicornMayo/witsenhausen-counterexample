import Mathlib.Probability.CDF

/-! Tail and interval probabilities for the local scalar comparison. -/
noncomputable section
namespace MainPaper.Local
open MeasureTheory Set

def tail (G : Measure ℝ) (t : ℝ) : ℝ := 1 - G.real (Iic t)

variable {G : Measure ℝ} [IsProbabilityMeasure G]

theorem map_neg_cdf (G : Measure ℝ) [IsProbabilityMeasure G] (t : ℝ) :
    (G.map (fun x => -x)).real (Iic t) = 1 - G.real (Iio (-t)) := by
  have he : (fun x : ℝ => -x) ⁻¹' Iic t = (Iio (-t))ᶜ := by
    rw [compl_Iio]
    exact Set.ext fun x => (show -x ≤ t ↔ -t ≤ x from neg_le)
  calc
    _ = G.real (Iio (-t))ᶜ := by
      rw [Measure.real, Measure.map_apply measurable_neg measurableSet_Iic, he]
      rfl
    _ = _ := by rw [measureReal_compl measurableSet_Iio, probReal_univ]

/-- Both omitted tails are open. For a closed retained interval symmetry
suffices even if the distribution has atoms at the endpoints. -/
theorem interval_mass (hs : G.map (fun x => -x) = G) {p q : ℝ} (hpq : p ≤ q) :
    G.real (Icc p q) = 1 - tail G (-p) - tail G q := by
  have h := map_neg_cdf G (-p)
  rw [hs, neg_neg] at h
  have hi : Iio p ⊆ Iic q := Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hpq)
  rw [← Iic_sdiff_Iio, measureReal_sdiff hi measurableSet_Iio, tail, tail, h]
  ring

theorem map_neg_of_tail_symm [NullSingletonClass G] (hs : ∀ x, G.real (Iic (-x)) = tail G x) :
    G.map (fun x => -x) = G := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [map_neg_cdf G t, measureReal_congr Iio_ae_eq_Iic, hs, tail]
  ring

#print axioms interval_mass
#print axioms map_neg_of_tail_symm
end MainPaper.Local
