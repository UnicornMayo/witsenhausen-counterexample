import FinalCore
import ForestComplete

namespace Grid
theorem short_certificate : Packed.Narrow := Forest.complete Packed.verified_sites
instance verified : Receipts := Packed.receipts short_certificate
theorem certified_graph : Results (make inputs) candidates := Packed.graph_result short_certificate

theorem certified_finishes (i : Pos) :
    Least (EndsAt (make inputs) i) (finish candidates i) :=
  Packed.all_finishes short_certificate i
#print axioms short_certificate
#print axioms verified
#print axioms certified_finishes
end Grid

namespace AppendixC.Source
open Grid Finset

theorem certified_sequence {n : ℕ} (z ξ : Fin (n+1) → ℝ) (A : Fin (n+1) → Bool)
    (hz : ∀ i, |z i| ≤ 24)
    (hA : ∀ i, A i = true → 0 ≤ ξ i ∧ ξ i ≤ 0.12)
    (hC : ∀ i, A i = false → 0.11 ≤ ξ i ∧ ξ i ≤ 0.34)
    (hsep : ∀ i : Fin n, 3.60 < z i.succ - z i.castSucc)
    (hsepA : ∀ i : Fin n, A i.castSucc = true ∨ A i.succ = true →
      4.20 < z i.succ - z i.castSucc) :
    ∃ B : Book (Fin (n+1)), B.edges = OrderedList.edges n ∧
      (∀ i, (B.A i).site = z i) ∧ (∀ i, B.trueMark i = ξ i) ∧
      (∀ i, (B.A i).mask = A i) ∧ B.Conclusion 0 (Fin.last n) :=
  sequence_of_short Grid.short_certificate z ξ A hz hA hC hsep hsepA

theorem certified_empty :
    let c := Grid.empty - Grid.delta
    CompleteAt (make inputs) c ∧ Fail (make inputs) c ∧
    scaled c ≤ ∫ _ : ℝ, (0.34:ℝ) ∂sourceMeasure := empty_of_short Grid.short_certificate

#print axioms certified_sequence
#print axioms certified_empty
#print axioms Grid.certified_graph
end AppendixC.Source

namespace AppendixC.Source.Book
open Grid MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I) (a b : I)

/-- The pointwise choice may vary with x. In particular the admissible
terms can be restricted to the ones incident on the current gap. -/
theorem comparison_le_majorant (y : ℝ → ℝ) (hy : Integrable y sourceMeasure)
    (ht : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ g, B.TrueTerm a b B.trueR g ∧ g x ≤ y x) :
    B.comparison a b ≤ (∫ x, y x ∂sourceMeasure) + B.trueCredit inputs := by
  unfold comparison
  refine add_le_add ?_ le_rfl
  apply integral_mono_ae (B.envelope_continuous a b B.trueR).integrableOn_Icc hy
  filter_upwards [source_support] with x hx
  obtain ⟨g,hg,hgx⟩ := ht x hx
  exact (B.envelope_le a b B.trueR hg x).trans hgx

/-- An explicit sufficient condition for the probability estimate in
terms of any proposed upper bound on the list comparison. -/
theorem probability_of_majorant (C : B.Conclusion a b) (y : ℝ → ℝ)
    (hy : Integrable y sourceMeasure)
    (ht : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ g, B.TrueTerm a b B.trueR g ∧ g x ≤ y x)
    (J : ℝ) (hj : (∫ x, y x ∂sourceMeasure) + B.trueCredit inputs ≤ J) :
    B.average a b ≤ J ∧
    (0.1670340399629289185 - J) /
      (0.1670340399629289185 - 0.1665333834297198835) ≤ B.passMass a b := by
  have hb := C.transfer.trans ((B.comparison_le_majorant a b y hy ht).trans hj)
  refine ⟨hb, (div_le_iff₀ (by norm_num : (0:ℝ) <
    0.1670340399629289185 - 0.1665333834297198835)).mpr ?_⟩
  linarith only [C.simultaneous,hb]

#print axioms comparison_le_majorant
#print axioms probability_of_majorant
end AppendixC.Source.Book
