import Paper
import SourceChain

namespace AppendixC.Source
open Grid Finset

/-- Appendix C in the coordinates of a genuine finite sequence.
The path order is automatic. A true Boolean label denotes type A. -/
theorem sequence [Grid.Receipts] {n : ℕ} (z ξ : Fin (n+1) → ℝ) (A : Fin (n+1) → Bool)
    (hz : ∀ i, |z i| ≤ 24)
    (hA : ∀ i, A i = true → 0 ≤ ξ i ∧ ξ i ≤ 0.12)
    (hC : ∀ i, A i = false → 0.11 ≤ ξ i ∧ ξ i ≤ 0.34)
    (hsep : ∀ i : Fin n, 3.60 < z i.succ - z i.castSucc)
    (hsepA : ∀ i : Fin n, A i.castSucc = true ∨ A i.succ = true →
      4.20 < z i.succ - z i.castSucc) :
    ∃ B : Book (Fin (n+1)), B.edges = OrderedList.edges n ∧
      (∀ i, (B.A i).site = z i) ∧ (∀ i, B.trueMark i = ξ i) ∧
      (∀ i, (B.A i).mask = A i) ∧ B.Conclusion 0 (Fin.last n) := by
  obtain ⟨B,hE,H,hz',hξ,hA'⟩ := OrderedList.realize z ξ A hz hA hC hsep hsepA
  exact ⟨B,hE,hz',hξ,hA',B.conclusions _ _ H⟩

/-- The zero-vertex list has no edge or vertex test. It fails the span
test and has the graph's empty price. -/
theorem no_sites [Grid.Receipts] :
    let c := Grid.empty - Grid.delta
    CompleteAt (make inputs) c ∧ Fail (make inputs) c ∧
    scaled c ≤ ∫ _ : ℝ, (0.34:ℝ) ∂sourceMeasure := by
  exact ⟨.inl (Int.sub_add_cancel _ _),.inl (.inl (Int.sub_add_cancel _ _)),empty_case⟩

#print axioms sequence
#print axioms no_sites
#print axioms Grid.exact_graph
#print axioms Grid.sound
#print axioms Layout.envelope
#print axioms Book.envelope_concave
#print axioms Book.chain_transfer
#print axioms Tilt.credit_transfer
#print axioms BinaryBox.good_floors
#print axioms SourceBox.verify_sound
#print axioms CubicBox.audit_sound
end AppendixC.Source
