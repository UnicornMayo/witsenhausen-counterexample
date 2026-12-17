import MeshTransfer
import Envelope

/-!
# The comparison theorem for a nonempty ordered list

The hypotheses on the sites and mark draws are collected in Book.
Chain orders its vertices and edges. The proof takes the finite checks listed in Grid.Receipts. Certified.lean
provides them for the concrete data.
-/
namespace AppendixC.Source.Book
open Grid Finset MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I) {a b : I}

/-- Any integrable comparison dominated from below, pointwise, by an
available true term suffices. The active term may depend on x. -/
theorem chain_comparison [Grid.Receipts] (path : Chain I univ B.edges a b)
    (y : ℝ → ℝ) (hy : Integrable y sourceMeasure)
    (ht : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ g, B.TrueTerm a b B.trueR g ∧ g x ≤ y x) :
    B.law.avg (fun o => net (B.sourceOnly inputs a b o + B.extra inputs o)) ≤
      (∫ x, y x ∂sourceMeasure) + B.trueCredit inputs := by
  choose f hf using fun o => Layout.fill (v:=B.vertex o) path (B.allowed o)
  exact B.comparison_transfer path f hf (Layout.envelope B path hf) y hy ht

/-- Specialization to the exact pointwise infimum over the whole-line
primitives. The position, mark and hat errors share one deduction. -/
theorem chain_transfer [Grid.Receipts] (path : Chain I univ B.edges a b) :
    B.law.avg (fun o => net (B.sourceOnly inputs a b o + B.extra inputs o)) ≤
      (∫ x, B.envelope a b B.trueR x ∂sourceMeasure) + B.trueCredit inputs := by
  choose f hf using fun o => Layout.fill (v:=B.vertex o) path (B.allowed o)
  exact B.envelope_transfer path f hf (Layout.envelope B path hf)

theorem chain_bound [Grid.Receipts] (path : Chain I univ B.edges a b) :
    0.1665333834297198835 ≤
      (∫ x, B.envelope a b B.trueR x ∂sourceMeasure) + B.trueCredit inputs := by
  choose f hf using fun o => Layout.fill (v:=B.vertex o) path (B.allowed o)
  exact B.envelope_bound path f hf (Layout.envelope B path hf)

end AppendixC.Source.Book
