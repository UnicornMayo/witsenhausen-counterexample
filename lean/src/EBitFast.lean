import EBit
import Mathlib.Algebra.Ring.GeomSum

/-! Closed-form repeated digits. These definitions avoid constructing
intermediate lists during kernel reduction. -/
namespace AppendixE.Bit
open Finset
variable {w n : ℕ} {x y : ℕ → ℕ}

def lanes (w n c : ℕ) : ℕ :=
  if w = 0 then c*n else c*((2^(w*n)-1)/(2^w-1))

theorem pack_const (w n c : ℕ) : pack w n (fun _ => c) = lanes w n c := by
  unfold lanes
  split_ifs with hw
  · subst w
    simp [pack,Nat.mul_comm]
  have ht : 1 < 2^w := Nat.lt_of_lt_of_le (by decide : 1 < 2^1)
    (Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hw))
  rw [Nat.pow_mul,←geom_sum_mul_of_one_le ht.le,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt ht)]
  exact (Finset.mul_sum _ _ c).symm

def shr (w n k x : ℕ) := (x &&& lanes w n (mask w k)) >>> k

theorem pack_shr (k : ℕ) (hx : ∀ i < n, x i < 2^w) :
    pack w n (fun i => x i >>> k) = shr w n k (pack w n x) := by
  rw [pack_shiftRight k hx,pack_const,shr]

theorem pack_lt (hx : ∀ i < n, x i < 2^w) : pack w n x < 2^(w*n) := by
  rw [Nat.pow_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    have hu := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have hv := hx n (Nat.lt_succ_self n)
    rw [pack_snoc,Nat.pow_succ',Nat.add_comm]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hv)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hu _

theorem pack_split (w a b : ℕ) (x : ℕ → ℕ) :
    pack w (a+b) x = pack w a x + 2^(w*a)*pack w b (fun i => x (a+i)) := by
  rw [pack,sum_range_add,pack,pack,Nat.pow_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.pow_add,Nat.mul_left_comm]

theorem pack_mod (hx : ∀ i < n, x i < 2^w) {b : ℕ} (hb : b ≤ n) :
    pack w n x % 2^(w*b) = pack w b x := by
  have hp := pack_lt (n:=b) (x:=x) (w:=w) fun i hi => hx i (hi.trans_le hb)
  rw [←Nat.add_sub_of_le hb,pack_split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]

theorem pack_div (hx : ∀ i < n, x i < 2^w) {a : ℕ} (ha : a ≤ n) :
    pack w n x / 2^(w*a) = pack w (n-a) (fun i => x (a+i)) := by
  have hp := pack_lt (n:=a) (x:=x) (w:=w) fun i hi => hx i (hi.trans_le ha)
  conv_lhs => rw [←Nat.add_sub_of_le ha,pack_split]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hp,Nat.zero_add]

theorem pack_window (hx : ∀ i < n, x i < 2^w) {a b : ℕ} (hab : a+b ≤ n) :
    ((pack w n x >>> (w*a)) &&& (2^(w*b)-1)) = pack w b (fun i => x (a+i)) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,pack_div hx (by omega : a ≤ n)]
  exact pack_mod (fun i hi => hx _ (by omega : a+i<n)) (by omega : b ≤ n-a)

#print axioms pack_shr
#print axioms pack_window
end AppendixE.Bit
