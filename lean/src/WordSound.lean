import WordCredit
import WordCheck

namespace SampleNat

private theorem channel_lt (n : Nat) : channel n < 2 := by
  unfold channel
  split <;> decide

private def via (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | q+1 => Nat.add (via f q) (f q)

private theorem via_congr (f g : Nat → Nat) (n : Nat) (h : ∀ q < n, f q = g q) :
    via f n = via g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [via, via, ih (fun q hq => h q (by omega)), h n (by omega)]

set_option maxRecDepth 4096 in
theorem sum65_congr {f g : Nat → Nat} (h : ∀ q < 65, f q = g q) :
    sum65 f = sum65 g := by
  change via f 65 = via g 65
  exact via_congr f g 65 h

theorem wordCredit_eq (k n m x y : Nat) (hk : 72 ≤ k) (hu : k < 160) :
    wordCredit k n m x y = credit k n m x y := by
  simp only [wordCredit, strict_eq, credit_def]
  apply sum65_congr
  intro q hq
  unfold fused term
  rw [(Rates.lookup hk hu (channel_lt n) hq).1, (Rates.lookup hk hu (channel_lt m) hq).2]
  rfl

#print axioms wordCredit_eq
end SampleNat
