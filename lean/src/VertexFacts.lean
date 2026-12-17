import Vertex
import PackedCut
import LongGrid
import LongTest
import FinishCheck

namespace Packed
open Grid PackedNat AppendixC.Source.Split

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

structure SiteFacts : Prop where
  costs : ∀ a : V, feeV a.1.val a.2.val = fee (make data) a
  weights : ∀ a : V, (weightV a.1.val a.2.val:Int) = ((make data).atV a).w
  endpoints : ∀ a : V, rightV a.1.val a.2.val = right (make data) a
  discs : ∀ a : V, discV a.1.val a.2.val =
    ((arm data a.1.val a.2.val).disc[320]?.getD 0)
  sites : ∀ a : V,
    fee (make data) (mirror a) = fee (make data) a ∧
    pot hints a ≤ right (make data) (mirror a) + fee (make data) a ∧
    finish hints a.1 ≤ pot hints a + right (make data) a ∧
    globalNet + delta ≤ pot hints a + right (make data) a ∧
    (a.1.val ≤ 630 → spanNet + delta ≤ pot hints a + right (make data) a)
  hits : finishHits (make data) hints = true

theorem facts (h : ∀ i : Pos, vertexRow i.val = true) : SiteFacts := by
  simp only [vertexRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have hrow (a : V) : siteTest a.1.val a.2.val = true :=
    List.all_eq_true.mp (h a.1).2 a.2.val (List.mem_range.mpr a.2.isLt)
  simp only [siteTest,decide_eq_true_eq] at hrow
  have hf (a : V) : feeV a.1.val a.2.val = fee (make data) a :=
    (hrow a).1.trans (fee_correct a)
  have hr (a : V) : rightV a.1.val a.2.val = right (make data) a :=
    (hrow a).2.2.1.trans (right_correct a)
  refine ⟨hf,?_,hr,?_,?_,?_⟩
  · intro a
    rw [(hrow a).2.1,w_correct]
  · intro a
    have hs := shortDisc_eq a.1 a.2 (b:=320) (by decide)
    rw [(hrow a).2.2.2.1,← hs,shortDisc,weighted]
    simp only [discounts,Nat.mod_mod]
  · intro a
    rw [← hf (mirror a),← hf a, ← hr (mirror a), ← hr a,pot_eq,finish_eq]
    exact (hrow a).2.2.2.2
  · apply List.all_eq_true.mpr
    intro i _
    obtain ⟨hi,he⟩ := (h i).1
    let n : Mark := ⟨hitV i.val,hi⟩
    refine List.any_eq_true.mpr ⟨n,List.mem_finRange n,?_⟩
    rw [decide_eq_true_eq,finish_eq,pot_eq,← hr (i,n)]
    exact he

theorem long_verified (h : SiteFacts) (i j : Pos) (hij : i.val+j.val+200 ≤ 960) :
    cells (make data) hints i j = true := by
  refine LongGrid.cells_ok LongGrid.checked (fun u => (finish_eq u).symm) ?_ i j hij
  intro x n
  rw [pot_eq,← h.costs (mirror (x,n)),← h.endpoints (x,n)]
  rfl
#print axioms long_verified
#print axioms facts
end Packed
