import FastPart
import FastCreditSound
import VertexFacts
import Input
namespace Packed
open Grid
set_option maxHeartbeats 1400000

def priceRaw (a b : V) : Int :=
  let i := a.1.val
  let j := b.1.val
  let n := a.2.val
  let m := b.2.val
  let k := sep a b
  if 200 ≤ k then rightV i n + rightV j m - Grid.empty else
    fastPart i n j m k +
      if 160 ≤ k then 0 else
        (SampleNat.credit k n m (weightV i n) (weightV j m) : Int)

def priceGap (a b : V) :=
  if key a ≤ key b then priceRaw a b else priceRaw b a

def tight (a : V) : Bool :=
  let s := parentV a.1.val a.2.val
  let u := fromKey s.toNat
  if s < 0 then decide (prefixV a.1.val a.2.val =
      rightV (mirror a).1.val a.2.val + feeV a.1.val a.2.val)
  else decide (ok u (mirror a) ∧ prefixV a.1.val a.2.val =
      prefixV u.1.val u.2.val + priceGap u (mirror a) + feeV a.1.val a.2.val)

def tightRow (i : Nat) : Bool := labels.all fun n =>
  tight (⟨i%961,Nat.mod_lt _ (by decide)⟩,n)

def winners : Bool :=
  let z : V := (939,24)
  let s : V := (630,10)
  let b : V := (130,14)
  let u : V := (630,6)
  let v : V := (179,2)
  decide (prefixV z.1.val z.2.val + rightV z.1.val z.2.val = globalNet+delta ∧
    prefixV s.1.val s.2.val + rightV s.1.val s.2.val = spanNet+delta ∧
    prefixV s.1.val s.2.val + priceGap s b + prefixV b.1.val b.2.val = longNet+delta ∧
    prefixV u.1.val u.2.val + priceGap u v + prefixV v.1.val v.2.val = shortNet+delta)

theorem winners_ok : winners = true := by decide +kernel

theorem raw_eq (H : SiteFacts) (a b : V) (h : 72 ≤ sep a b) :
    priceRaw a b = Grid.raw (make data) a b := by
  unfold priceRaw Grid.raw
  dsimp only
  by_cases hu : 200 ≤ sep a b
  · rw [ite_eq_left hu,ite_eq_left hu,H.endpoints a,H.endpoints b]
  rw [ite_eq_right hu,ite_eq_right hu,fastPart_eq H.endpoints H.discs a b h (by omega)]
  by_cases hv : 160 ≤ sep a b
  · rw [ite_eq_left hv,ite_eq_left hv]
  rw [ite_eq_right hv,ite_eq_right hv,SampleNat.credit_eq a b _ _ h (by omega),
    H.weights a,H.weights b]

theorem gap_eq (H : SiteFacts) (a b : V) (h : 72 ≤ sep a b) :
    priceGap a b = gap (make data) a b := by
  unfold priceGap gap
  split
  · exact raw_eq H a b h
  · exact raw_eq H b a (by unfold sep at *; omega)

theorem holds_ok (H : SiteFacts) : holds (make data) hints = true := by
  have h := winners_ok
  have hl := gap_eq H (630,10) (130,14) (by decide)
  have hs := gap_eq H (630,6) (179,2) (by decide)
  simp only [winners,holds,decide_eq_true_eq, pot_eq, ← H.endpoints,← hl,← hs] at *
  exact h

lemma tight_ok (H : SiteFacts) (a : V) (ha : tight a = true) :
    single (make data) hints a = true := by
  rw [single]
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨H.sites a, ?_⟩
  simp only [tight] at ha
  rw [parent_eq,pot_eq,← H.costs a]
  split at ha
  · rename_i h
    rw [ite_eq_left h,← H.endpoints]
    exact ha
  · rename_i h
    rw [ite_eq_right h,decide_eq_true_eq,pot_eq]
    rw [decide_eq_true_eq] at ha
    have he := ha.1
    unfold ok at he
    rw [← gap_eq H _ _ (by omega)]
    exact ha

theorem all_single (H : SiteFacts) (ht : ∀ i : Pos, tightRow i.val = true) (a : V) :
    single (make data) hints a = true := by
  have h := List.all_eq_true.mp (ht a.1) a.2 (List.mem_finRange _)
  rw [show (⟨a.1.val%961, Nat.mod_lt _ (by decide)⟩ : Pos) = a.1 from Fin.ext (Nat.mod_eq_of_lt a.1.isLt)] at h
  exact tight_ok H a h

#print axioms holds_ok
#print axioms all_single
end Packed
