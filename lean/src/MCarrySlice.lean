import MCarryShift

/-! The region between the rank map and the diagonal. Half-closed
intervals in the action-rank variable retain the jump at the upper rank. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set
set_option maxHeartbeats 1300000

def area (Q : ℝ → ℝ) (v u : ℝ) := ∫ r in u..v, Q r - Q u

def slice (D : Shift) (Q : ℝ → ℝ) (r u : ℝ) :=
  if u ≤ r ∧ r < D.v u then Q r - Q u
  else if D.v u ≤ r ∧ r < u then Q u - Q r else 0

theorem segment {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) : Icc p q ⊆ U :=
  fun _ hx => ⟨hp.1.trans_le hx.1,hx.2.trans_lt hq.2⟩

variable (D : Shift) {Q : ℝ → ℝ}

theorem slice_meas (h : Measurable Q) : Measurable (Function.uncurry (slice D Q)) := by
  have hm : Measurable (fun p : ℝ × ℝ => D.v p.2) := D.v.continuous.measurable.comp measurable_snd
  exact Measurable.ite ((measurableSet_le measurable_snd measurable_fst).inter
    (measurableSet_lt measurable_fst hm)) ((h.comp measurable_fst).sub (h.comp measurable_snd))
    (Measurable.ite ((measurableSet_le hm measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
      ((h.comp measurable_snd).sub (h.comp measurable_fst)) measurable_const)

theorem slice_pos (h : MonotoneOn Q U) {r u : ℝ} (hr : r ∈ U) (hu : u ∈ U) :
    0 ≤ slice D Q r u := by
  unfold slice
  split
  · rename_i h₁
    exact sub_nonneg.mpr (h hu hr h₁.1)
  split
  · rename_i h₂
    exact sub_nonneg.mpr (h hr hu h₂.2.le)
  exact le_rfl

theorem along_up (Q : ℝ → ℝ) {r : ℝ} (h : D.v.symm r ≤ r) :
    slice D Q r = (Ioc (D.v.symm r) r).indicator (fun u => Q r - Q u) := by
  funext u
  have ht : ¬ (D.v u ≤ r ∧ r < u) := fun hu =>
    hu.2.not_ge ((D.v.le_symm_apply.mpr hu.1).trans h)
  simp only [slice,ht,ite_false,indicator,mem_Ioc,D.v.symm_apply_lt,and_comm]

theorem along_down (Q : ℝ → ℝ) {r : ℝ} (h : r ≤ D.v.symm r) :
    slice D Q r = (Ioc r (D.v.symm r)).indicator (fun u => Q u - Q r) := by
  funext u
  have ht : ¬ (u ≤ r ∧ r < D.v u) := fun hu =>
    (D.v.symm_apply_lt.mpr hu.2).not_ge (hu.1.trans h)
  simp only [slice,ht,ite_false,indicator,mem_Ioc,D.v.le_symm_apply,and_comm]

theorem slice_area (Q : ℝ → ℝ) {u : ℝ} (hu : u ∈ U) :
    (∫ r, slice D Q r u ∂R) = area Q (D.v u) u := by
  have hv := (D.mem_iff u).mpr hu
  rcases le_total u (D.v u) with h|h
  · have he : (fun r => slice D Q r u) =
        (Ico u (D.v u)).indicator (fun r => Q r - Q u) := by
      funext r
      have ht : ¬ (D.v u ≤ r ∧ r < u) := fun hr => hr.2.not_ge (h.trans hr.1)
      simp only [slice,ht,ite_false,indicator,mem_Ico]
    rw [he,integral_indicator measurableSet_Ico,R,
      Measure.restrict_restrict_of_subset (Ico_subset_Icc_self.trans (segment hu hv)),
      integral_Ico_eq_integral_Ioc,area,intervalIntegral.integral_of_le h]
  · have he : (fun r => slice D Q r u) =
        (Ico (D.v u) u).indicator (fun r => Q u - Q r) := by
      funext r
      have ht : ¬ (u ≤ r ∧ r < D.v u) := fun hr => hr.2.not_ge (h.trans hr.1)
      simp only [slice,ht,ite_false,indicator,mem_Ico]
    rw [he,integral_indicator measurableSet_Ico,R,
      Measure.restrict_restrict_of_subset (Ico_subset_Icc_self.trans (segment hv hu)),
      integral_Ico_eq_integral_Ioc,area,intervalIntegral.integral_of_ge h,←integral_neg]
    simp only [neg_sub]

end MainPaper.Carry
