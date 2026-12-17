import MiddleNodes

namespace Middle
open Grid Packed

def score (a b : Grid.V) : Int :=
  if 18*((sep a b:Int)+1) > radius a.2.val+radius b.2.val+200 then
    lowCost a.1.val a.2.val + lowCost b.1.val b.2.val - lowP.total
  else
    highCost a.1.val a.2.val + highCost b.1.val b.2.val - highP.total

theorem pair (a b : Grid.V) (hl : 160 ≤ sep a b) :
    due a.1.val a.2.val ≤ score a b ∧ due b.1.val b.2.val ≤ score a b ∧
    (a.1.val ≤ 630 → b.1.val ≤ 630 → (threshold:Int) ≤ score a b) := by
  unfold sep at hl
  have hs : a.1.val+b.1.val ≤ 800 := by omega
  obtain ⟨_,ha,ha'⟩ := node (by omega : a.1.val ≤ 800) a.2.isLt
  obtain ⟨_,hb,hb'⟩ := node (by omega : b.1.val ≤ 800) b.2.isLt
  unfold score
  split
  next h =>
    exact ha.pair hb low_ordered (low_limit hs a.2.isLt b.2.isLt h)
  next => exact ha'.pair hb' high_ordered hs

theorem need_bound {a b : Grid.V} {s : Int}
    (hl : 160 ≤ sep a b) (hu : sep a b < 200)
    (hs : 0 ≤ s) (h : a.1.val ≤ 630 → b.1.val ≤ 630 → (threshold:Int) ≤ s) :
    need a b ≤ s := by
  have hp : ¬ passes a b := by
    intro ht
    have hh := ht.2.1
    split at hh <;> first | omega | split at hh <;> omega
  simp only [need, ite_eq_right hp, ite_eq_right (by omega : ¬200 ≤ sep a b)]
  split
  next ht =>
    rw [← threshold_eq]
    exact h ht.1 (Nat.le_trans ht.2 (by decide))
  next => exact hs

theorem target_bound
    (hc : ∀ a : Grid.V, feeV a.1.val a.2.val = fee (make data) a)
    (a b : Grid.V) (hl : 160 ≤ sep a b) (hu : sep a b < 200) :
    target (make data) hints a b ≤ score a b := by
  obtain ⟨ha,hb,hf⟩ := pair a b hl
  have hd (v : Grid.V) : demand (make data) hints v = due v.1.val v.2.val := by
    rw [demand, pot_eq, pot_eq, ← hc (mirror v)]
    rfl
  have hsym : sep b a = sep a b := by unfold sep; omega
  have hs : 0 ≤ score a b :=
    Int.le_trans (node (show a.1.val ≤ 800 by unfold sep at hl; omega) a.2.isLt).1 ha
  unfold target
  rw [hd, hd]
  exact Int.max_le.mpr ⟨Int.max_le.mpr ⟨ha,hb⟩,
    Int.max_le.mpr ⟨need_bound hl hu hs hf, need_bound (hsym.symm ▸ hl)
      (hsym.symm ▸ hu) hs (fun h₁ h₂ => hf h₂ h₁)⟩⟩

end Middle
