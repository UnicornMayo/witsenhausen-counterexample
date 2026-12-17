import MeshSupport
import SourceEnvelope
import TiltRadius
import Layout

/-! Joint location and mesh transfer for the ordered list. -/
noncomputable section
namespace AppendixC.Source.Book
open MeasureTheory Grid Finset

variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I) {a b : I}

/-- It suffices to have one admissible true term at each source point.
The choice of this term need not be measurable. -/
theorem comparison_transfer [Grid.Receipts] (path : Chain I univ B.edges a b)
    (f : B.Outcome → ℕ → ℤ)
    (hf : ∀ o, Layout.Fits (B.vertex o) B.edges a b (f o))
    (he : B.NodeEnvelope a b (fun o i => f o (Layout.addr i)))
    (y : ℝ → ℝ) (hy : Integrable y sourceMeasure)
    (ht : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ g, B.TrueTerm a b B.trueR g ∧ g x ≤ y x) :
    B.law.avg (fun o => net (B.sourceOnly inputs a b o + B.extra inputs o)) ≤
      (∫ x, y x ∂sourceMeasure) + B.trueCredit inputs := by
  have hs (o : B.Outcome) := Layout.whole B path (hf o)
  have h := he.transfer y hy (fun x hx => B.draw_support B.drawnR_le (ht x hx))
    (fun o => (hs o).2)
  simp_rw [fun o => (hs o).1]
  exact h

/-- The right side is exactly the integral of the global envelope with the
unrounded binary and mark terms. The left side is the expected net graph
price on the single common draw, including the published deduction. -/
theorem envelope_transfer [Grid.Receipts] (path : Chain I univ B.edges a b)
    (f : B.Outcome → ℕ → ℤ)
    (hf : ∀ o, Layout.Fits (B.vertex o) B.edges a b (f o))
    (he : B.NodeEnvelope a b (fun o i => f o (Layout.addr i))) :
    B.law.avg (fun o => net (B.sourceOnly inputs a b o + B.extra inputs o)) ≤
      (∫ x, B.envelope a b B.trueR x ∂sourceMeasure) + B.trueCredit inputs := by
  apply B.comparison_transfer path f hf he _ (B.envelope_continuous a b B.trueR).integrableOn_Icc
  intro x _
  obtain ⟨g, hg, h⟩ := B.envelope_attained a b B.trueR x
  exact ⟨g,hg,h.le⟩

theorem envelope_bound [Grid.Receipts] (path : Chain I univ B.edges a b)
    (f : B.Outcome → ℕ → ℤ)
    (hf : ∀ o, Layout.Fits (B.vertex o) B.edges a b (f o))
    (he : B.NodeEnvelope a b (fun o i => f o (Layout.addr i))) :
    0.1665333834297198835 ≤
      (∫ x, B.envelope a b B.trueR x ∂sourceMeasure) + B.trueCredit inputs := by
  have hc := B.law.mono (f:=fun _ => 0.1665333834297198835) (g:=fun o =>
    net (B.sourceOnly inputs a b o + B.extra inputs o)) (B.lower_net path)
  apply le_trans _ (B.envelope_transfer path f hf he)
  simpa only [Law.avg, ← sum_mul, B.law.total, one_mul] using hc

end AppendixC.Source.Book
