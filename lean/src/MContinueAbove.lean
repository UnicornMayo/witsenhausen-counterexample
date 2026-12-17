import MContinueOrder

/-! The support order in Theorem 5.3 applies to the discarded part, the
terminal part, and the tail, in that order. One point in the nonempty
terminal support suffices for the comparison with the discarded part. -/
namespace MainPaper.Continue
open MeasureTheory

theorem Terminal.to_full {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} (h : Terminal μ ν) (ht : Above ν t) : Above μ t := by
  obtain ⟨z, hz⟩ : ν.support.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun he => h.pos (Measure.support_eq_empty_iff.mp he))
  intro x hx
  rw [← Measure.sub_add_cancel_of_le h.le, Measure.support_add] at hx
  rcases hx with hx | hx
  · exact (h.order x hx z hz).trans (ht z hz)
  exact ht x hx

theorem Terminal.tail_above {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Terminal μ ν) {H : Measure ℝ} {S : ℝ → ℝ} (hS : Measurable S)
    (ho : ∀ s ∈ ν.support, ∀ t ∈ (H.map S).support, s ≤ t) :
    ∀ᵐ x ∂H, Above μ (S x) := by
  apply ae_of_ae_map (p := Above μ) hS.aemeasurable
  filter_upwards [Measure.support_mem_ae] with t ht
  exact h.to_full (fun s hs => ho s hs t ht)

#print axioms Terminal.to_full
#print axioms Terminal.tail_above
end MainPaper.Continue
