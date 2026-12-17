import XVerifiedE

/-! Lemma E.10 on the manuscript's closed domain.  The coordinates
p, q and s are arbitrary.  The comparison chooses its own reference
switches, so no admissible realized path is required. -/
noncomputable section
namespace WitsExt
open AppendixE Set

/-- The square calculation covers the entire spacing domain in E.10.
The lower bound of E.1 is used only at means at least ten. -/
theorem pair_floor {z d : ℝ} (hz : z ≤ 17) (hd : 5.80 ≤ d)
    (ho : 10 ≤ z → 6.10 + 0.15 * (min z 12 - 10) ≤ d) :
    5.8 + 0.6 * max z 0 * (z - 10) / 119 ≤ d := by
  rcases le_total z 10 with h|h
  · linarith only [hd, mul_nonpos_of_nonneg_of_nonpos (le_max_right z 0) (sub_nonpos.mpr h)]
  rw [max_eq_left (by linarith only [h])]
  have hb := ho h
  rcases le_total z 12 with hl|hl
  · rw [min_eq_left hl] at hb
    linarith only [hb, h, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  rw [min_eq_right hl] at hb
  linarith only [hb, mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z + 7 by linarith only [h])]

/-- The left label has rate zero. The right labels have rates zero and
Θ. All three comparisons apply at z = 0, using their own one-sided values. -/
theorem pair_test_domain {z d : ℝ} (hz : z ∈ Icc (-3.75) 17)
    (hd : d ∈ Icc 5.80 8.26)
    (ho : 10 ≤ z → 6.10 + 0.15 * (min z 12 - 10) < d) (p q s : ℝ) :
    let e : Edge := ⟨p, q, s, z, z+d⟩
    (z ≤ 0 → Chart.Conclusion e .inner) ∧
    (0 ≤ z → Chart.Conclusion e .outer ∧ Chart.Conclusion e .terminal) := by
  intro e
  have hgap : e.d ∈ Icc e.floor 8.26 := by
    rw [show e.d = d from add_sub_cancel_left z d]
    exact ⟨pair_floor hz.2 hd.1 (fun h => (ho h).le), hd.2⟩
  exact ⟨fun h => mean_test (f := .inner) ⟨hz.1, h⟩ hgap,
    fun h => ⟨mean_test (f := .outer) ⟨h, hz.2⟩ hgap,
      mean_test (f := .terminal) ⟨h, hz.2⟩ hgap⟩⟩

#print axioms pair_floor
#print axioms pair_test_domain
end WitsExt
