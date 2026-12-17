import ExactGraph
import ShortSweep
namespace Packed
open Grid
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- Both Bellman inequalities and every simultaneous failure and spacing
threshold at a given oriented pair of labels. -/
def required (a b : V) : Int :=
  max (max (prefixV a.1.val a.2.val + prefixV (960-a.1.val) a.2.val - feeV (960-a.1.val) a.2.val)
    (prefixV b.1.val b.2.val + prefixV (960-b.1.val) b.2.val - feeV (960-b.1.val) b.2.val))
    (max (need a b) (need b a))

def comparePair (a b : V) : Bool :=
  if key a ≤ key b ∧ ok a b then
    decide (required a b ≤ prefixV a.1.val a.2.val + prefixV b.1.val b.2.val + priceRaw a b)
  else true

def compareAt (i j : Pos) :=
  labels.all fun n => labels.all fun m => comparePair (i,n) (j,m)

def testAt (k i : Nat) :=
  compareAt ⟨i%961,Nat.mod_lt _ (by decide)⟩ ⟨(960-k-i)%961,Nat.mod_lt _ (by decide)⟩

theorem required_eq (H : SiteFacts) (a b : V) :
    required a b = target (make data) hints a b := by
  simp only [required,target,demand,pot_eq,← H.costs,mirror]

theorem compare_implies (H : SiteFacts) (a b : V) (hu : sep a b < 200)
    (hc : comparePair a b = true) : atPair (make data) hints a b = true := by
  by_cases h : key a ≤ key b ∧ ok a b
  · have hsep : 72 ≤ sep a b := by have he := h.2; unfold ok at he; omega
    rw [comparePair,ite_eq_left h,decide_eq_true_eq,required_eq H,raw_eq H a b hsep] at hc
    rw [atPair,ite_eq_left h,fast]
    simp only [Grid.raw,ite_eq_right (not_le.mpr hu)] at hc
    simp only [pot_eq]
    by_cases hcut : 160 ≤ sep a b
    · rw [ite_eq_left hcut] at hc
      rw [ite_eq_left hcut,decide_eq_true_eq]; omega
    · rw [ite_eq_right hcut] at hc
      rw [ite_eq_right hcut,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      exact Or.inr (by omega)
  rw [atPair,ite_eq_right h]

theorem direct (H : SiteFacts) (i j : Pos)
    (hu : 960 < i.val+j.val+200)
    (h : compareAt i j = true) : cells (make data) hints i j = true := by
  rw [cells]; split
  · rfl
  rw [ite_eq_right (by omega)]
  simp only [compareAt,List.all_eq_true] at h ⊢
  exact fun n hn m hm => compare_implies H (i,n) (j,m) (by unfold sep; dsimp; omega) (h n hn m hm)

/-- A partition by site spacing k and left site-grid index i.
The right endpoint of the pair is stored in reflected coordinates. -/
def StripOK (k : Nat) : Prop :=
  ∀ i : Nat, i ≤ (960-k)/2 → testAt k i = true

def Remainder : Prop := ∀ k : Nat, 72 ≤ k → k < 160 → StripOK k

def Narrow : Prop := ∀ i j : Pos, i.val ≤ j.val → i.val+j.val+72 ≤ 960 →
  960 < i.val+j.val+160 → cells (make data) hints i j = true

theorem close_narrow (H : SiteFacts) (h : Remainder) : Narrow := by
  intro i j ho hl hu
  let k := 960-i.val-j.val
  have hi : i.val ≤ (960-k)/2 := by unfold k; omega
  have hv := h k (by unfold k; omega) (by unfold k; omega) i.val hi
  unfold testAt at hv
  rw [show (⟨i.val%961,Nat.mod_lt _ (by decide)⟩ : Pos) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
      show (⟨(960-k-i.val)%961,Nat.mod_lt _ (by decide)⟩ : Pos) = j by
        apply Fin.ext; dsimp; unfold k; omega] at hv
  exact direct H i j (by omega) hv

theorem close_rest (h : Narrow) (hm : ∀ i j : Pos, 160 ≤ 960-(i.val+j.val) →
    960-(i.val+j.val) < 200 → cells (make data) hints i j = true) :
    shortSweep (make data) hints = true := by
  simp only [shortSweep,shortRow,List.all_eq_true]
  intro i _ j _
  split
  · rfl
  by_cases hskip : 960 < i.val+j.val+72 ∨ j.val < i.val
  · rw [cells,ite_eq_left hskip]
  by_cases hb : i.val+j.val+160 ≤ 960
  · exact hm i j (by omega) (by omega)
  · exact h i j (by omega) (by omega) (by omega)

#print axioms close_narrow
#print axioms close_rest
end Packed
