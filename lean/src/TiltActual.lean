import TiltCharge
import FromSource
import ActualSamples

/-!
# The checked binary and mark ledger for the actual rows

The binary table and the exact Gaussian weights enter through Receipts.
The general theorems in TiltCharge and its analytic imports use kernel proofs.
-/

namespace AppendixC.Source.Book
open MeasureTheory Grid
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I)

theorem actual_ledger [Grid.Receipts] :
    B.law.avg (fun o => (B.extra inputs o : ℝ)/(S:ℝ)^2) ≤ B.trueCredit inputs :=
  B.ledger inputs samples_ok Grid.weights_ok

/-- Combined expected-net inequality, conditional on the source-column and
geometric support hypotheses. No binary or mark-column hypothesis remains. -/
theorem net_transfer [Grid.Receipts] {X K : Type*} [MeasurableSpace X] [Fintype K]
    (μ : Measure X) [IsFiniteMeasure μ] (hat : K → X → ℝ) (y : X → ℝ)
    (node : B.Outcome → K → ℤ) (mass : K → ℤ)
    (hμ : μ.real Set.univ ≤ 1) (hhat : ∀ i, Integrable (hat i) μ) (hy : Integrable y μ)
    (hpoint : ∀ᵐ x ∂μ, ∃ (draw : B.Outcome → ℝ) (q : Law K),
      Support B.law (1/20) (y x) draw ∧ q.w = (fun i => hat i x) ∧
      ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S))
    (hmass : ∀ i, (mass i : ℝ) / S ≤ ∫ x, hat i x ∂μ)
    (hT : ∑ i, mass i = 1999871702)
    (hfloor : ∀ o i, -20000000 ≤ node o i) :
    B.law.avg (fun o => net ((∑ i, mass i * node o i) + B.extra inputs o)) ≤
      (∫ x, y x ∂μ) + B.trueCredit inputs :=
  expected_net μ B.law hat y node mass (B.extra inputs) (B.trueCredit inputs)
    hμ hhat hy hpoint hmass hT hfloor B.actual_ledger

#print axioms Tilt.tiltcredit
#print axioms Tilt.credit_transfer
#print axioms Tilt.vertex_adjacent
#print axioms GridSite.mesh_transfer
#print axioms charge_transfer
#print axioms Book.allowed
#print axioms Book.ledger
#print axioms actual_ledger
#print axioms net_transfer

end
end AppendixC.Source.Book

