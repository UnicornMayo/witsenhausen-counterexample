import Direct
import CheckTight
import FreshSound
import MiddleSound
import SiteChecks
import SampleKernel
import CubicKernel
import KernelActual
import Overview
import FinishProof

/-! The fully checked reduction to short, two-site Bellman inequalities.
The final proof discharges these inequalities in ForestComplete. -/
namespace Packed
open Grid

theorem verified_sites : SiteFacts := facts vertexRow_checked

theorem verified_winners : holds (make data) hints = true := holds_ok verified_sites
theorem verified_single : ∀ a, single (make data) hints a = true :=
  all_single verified_sites (fun i => freshRow_eq _ (freshRow_checked i))
theorem verified_long (i j : Pos) (h : i.val+j.val+200 ≤ 960) :
    cells (make data) hints i j = true := long_verified verified_sites i j h

theorem verified_middle (i j : Pos) (hl : 160 ≤ 960-(i.val+j.val))
    (hu : 960-(i.val+j.val) < 200) : cells (make data) hints i j = true :=
  middle_verified verified_sites i j hl hu

theorem graph_checked (h : Narrow) :
    check inputs candidates = true :=
  assemble verified_winners verified_single verified_long (close_rest h verified_middle)

theorem receipts (h : Narrow) : Receipts where
  accepted := graph_checked h
  sample_check := _root_.sample_check
  source_check := SourceKernel.actual_source
  cubic_check := CubicBox.kernel_audit
  shape_check := Packed.shape_check
  source_total := Packed.source_total
  source_length := Packed.source_length

theorem graph_result (h : Narrow) :
    Results (make inputs) candidates := Grid.sound (graph_checked h)

theorem all_finishes (h : Narrow) (i : Pos) :
    Least (EndsAt (make inputs) i) (finish candidates i) :=
  Grid.finish_exact (graph_checked h) verified_sites.hits i

#print axioms verified_sites
#print axioms verified_winners
#print axioms verified_single
#print axioms verified_long
#print axioms verified_middle
#print axioms graph_result
#print axioms all_finishes
#print axioms receipts
end Packed


namespace AppendixC.Source
open Grid
theorem sequence_of_short (short : Packed.Narrow) {n : ℕ} (z ξ : Fin (n+1) → ℝ) (A : Fin (n+1) → Bool)
    (hz : ∀ i, |z i| ≤ 24)
    (hA : ∀ i, A i = true → 0 ≤ ξ i ∧ ξ i ≤ 0.12)
    (hC : ∀ i, A i = false → 0.11 ≤ ξ i ∧ ξ i ≤ 0.34)
    (hsep : ∀ i : Fin n, 3.60 < z i.succ - z i.castSucc)
    (hsepA : ∀ i : Fin n, A i.castSucc = true ∨ A i.succ = true →
      4.20 < z i.succ - z i.castSucc) :
    ∃ B : Book (Fin (n+1)), B.edges = OrderedList.edges n ∧
      (∀ i, (B.A i).site = z i) ∧ (∀ i, B.trueMark i = ξ i) ∧
      (∀ i, (B.A i).mask = A i) ∧ B.Conclusion 0 (Fin.last n) :=
  letI := Packed.receipts short
  sequence z ξ A hz hA hC hsep hsepA

theorem empty_of_short (short : Packed.Narrow) :
    let c := Grid.empty - Grid.delta
    CompleteAt (make inputs) c ∧ Fail (make inputs) c ∧
    scaled c ≤ ∫ _ : ℝ, (0.34:ℝ) ∂sourceMeasure := by
  let := Packed.receipts short
  exact no_sites

#print axioms sequence_of_short
#print axioms empty_of_short

end AppendixC.Source
