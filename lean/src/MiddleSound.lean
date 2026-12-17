import MiddlePair
import FastPart
import VertexFacts

namespace Packed
open Grid Middle

theorem middle_score (h : SiteFacts) (a b : Grid.V) (hl : 160 ≤ sep a b)
    (hu : sep a b < 200) :
    Middle.score a b = pot hints a + pot hints b + part (make data) a b := by
  rw [← fastPart_eq h.endpoints h.discs a b (by omega) hu, pot_eq, pot_eq]
  unfold Middle.score fastPart
  simp only [ite_eq_left hl, low_total, high_total]
  split
  · unfold lowCost
    ring
  · unfold highCost
    ring

theorem middle_pair (h : SiteFacts) (a b : Grid.V) (hl : 160 ≤ sep a b)
    (hu : sep a b < 200) : atPair (make data) hints a b = true := by
  have ht := target_bound h.costs a b hl hu
  rw [middle_score h a b hl hu] at ht
  unfold atPair
  split
  · simp only [fast, ite_eq_left hl, decide_eq_true_eq]
    omega
  · rfl

theorem middle_verified (h : SiteFacts) (i j : Grid.Pos) (hl : 160 ≤ 960-(i.val+j.val))
    (hu : 960-(i.val+j.val) < 200) : cells (make data) hints i j = true := by
  unfold cells
  split
  · rfl
  · rw [ite_eq_right (by omega : ¬ i.val+j.val+200 ≤ 960)]
    refine List.all_eq_true.mpr fun n _ => List.all_eq_true.mpr fun m _ => ?_
    exact middle_pair h (i,n) (j,m) hl hu

#print axioms middle_verified
end Packed
