import BlockPrice
import Direct
import WordSound

namespace Packed
open Grid

theorem call_eq (u : Nat) (f : Nat → α) : call u f = f u := by cases u <;> rfl

theorem vecSum_eq (k n m x y : Nat) (hk : 72 ≤ k) (hu : k < 160) :
    vecSum k n m x y = SampleNat.credit k n m x y := by
  rw [← SampleNat.wordCredit_eq _ _ _ _ _ hk hu]
  simp only [vecSum,SampleNat.wordCredit,SampleNat.strict_eq]

lemma fresh_value (i n j m k : Nat) (hk : 72 ≤ k) :
    fresh i n j m k =
    if 200 ≤ k then rightV i n + rightV j m - Grid.empty else
      fastPart i n j m k + if 160 ≤ k then 0 else
        (SampleNat.credit k n m (weightV i n) (weightV j m):Int) := by
  unfold fresh
  by_cases hu : 160 ≤ k
  · simp only [ite_eq_left hu]
  · rw [vecSum_eq _ _ _ _ _ hk (by omega)]

theorem freshRaw_eq (a b : V) (h : ok a b) : freshRaw a b = priceRaw a b := by
  simp only [freshRaw,call_eq]
  exact fresh_value a.1.val a.2.val b.1.val b.2.val (sep a b) (by unfold ok at h; omega)

theorem freshGap_eq (a b : V) (h : ok a b) : freshGap a b = priceGap a b := by
  unfold freshGap priceGap
  split
  · exact freshRaw_eq _ _ h
  · exact freshRaw_eq _ _ (ok_symm h)

theorem freshRow_eq (i : Nat) (h : freshRow i = true) : tightRow i = true := by
  simp only [freshRow,tightRow,List.all_eq_true] at *
  intro n hn
  have hc := h n hn
  unfold freshTight at hc
  unfold tight
  dsimp only at *
  split at hc
  · rename_i he; rw [ite_eq_left he]; exact hc
  · rename_i he
    rw [decide_eq_true_eq] at hc
    rw [ite_eq_right he,decide_eq_true_eq,← freshGap_eq _ _ hc.1]
    exact hc

def rowPair (a b : V) : Bool :=
  if key a ≤ key b ∧ ok a b then
    decide (required a b ≤ prefixV a.1.val a.2.val + prefixV b.1.val b.2.val + freshRaw a b)
  else true

theorem rowPair_eq (a b : V) : rowPair a b = comparePair a b := by
  unfold rowPair comparePair
  split
  · rename_i h; rw [freshRaw_eq _ _ h.2]
  · rfl

def takeRow (k i n : Nat) :=
  labels.all fun m => rowPair
    (⟨i%961,Nat.mod_lt _ (by decide)⟩,⟨n%38,Nat.mod_lt _ (by decide)⟩)
    (⟨(960-k-i)%961,Nat.mod_lt _ (by decide)⟩,m)
def takeCell (k i : Nat) := (List.range 38).all (takeRow k i)

theorem takeCell_eq (k i : Nat) (hc : takeCell k i = true) : testAt k i = true := by
  simp only [takeCell,takeRow,List.all_eq_true,rowPair_eq] at hc
  simp only [testAt,compareAt,List.all_eq_true]
  intro n _ m hm
  have h := hc n.val (List.mem_range.mpr n.isLt) m hm
  rw [show (⟨n.val%38,Nat.mod_lt _ (by decide)⟩ : Mark) = n from Fin.ext (Nat.mod_eq_of_lt n.isLt)] at h
  exact h
#print axioms freshRow_eq
#print axioms takeCell_eq
end Packed
