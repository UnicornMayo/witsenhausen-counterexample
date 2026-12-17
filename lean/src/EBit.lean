import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Unsigned lanes packed from the least significant end. A single
integer AND and a single shift implement simultaneous lane truncation. -/
namespace AppendixE.Bit
open Finset

def pack (w n : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, x i * (2^w)^i

def mask (w k : ℕ) : ℕ := 2^w-2^k

variable {w n : ℕ} {x y : ℕ → ℕ}

@[simp] theorem pack_zero (w : ℕ) (x : ℕ → ℕ) : pack w 0 x = 0 := by simp [pack]

theorem pack_cons (w n : ℕ) (x : ℕ → ℕ) :
    pack w (n+1) x = x 0 + 2^w * pack w n (fun i => x (i+1)) := by
  rw [pack,pack,sum_range_succ',pow_zero,Nat.mul_one,Nat.add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.pow_succ',Nat.mul_left_comm]

theorem pack_snoc (w n : ℕ) (x : ℕ → ℕ) :
    pack w (n+1) x = pack w n x + x n * (2^w)^n := sum_range_succ _ _

theorem pack_congr (h : ∀ i < n, x i = y i) : pack w n x = pack w n y :=
  sum_congr rfl fun i hi => congrArg (· * (2^w)^i) (h i (mem_range.mp hi))

theorem pack_mul (w n c : ℕ) (x : ℕ → ℕ) :
    pack w n (fun i => c*x i) = c*pack w n x := by
  simp only [pack,mul_sum,Nat.mul_assoc]

theorem and_cons {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) (x y : ℕ) :
    (a &&& b) + 2^w * (x &&& y) = ((a+2^w*x) &&& (b+2^w*y)) := by
  have h := Nat.mod_add_div ((a+2^w*x) &&& (b+2^w*y)) (2^w)
  rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.and_div_two_pow,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.zero_add,Nat.zero_add] at h
  exact h

theorem pack_and (hx : ∀ i < n, x i < 2^w) (hy : ∀ i < n, y i < 2^w) :
    pack w n (fun i => x i &&& y i) = (pack w n x &&& pack w n y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pack_cons,pack_cons w n x,pack_cons w n y,
      ih (x:=fun i => x (i+1)) (y:=fun i => y (i+1))
        (fun i hi => hx _ (Nat.succ_lt_succ hi)) (fun i hi => hy _ (Nat.succ_lt_succ hi))]
    exact and_cons (hx 0 (Nat.zero_lt_succ _)) (hy 0 (Nat.zero_lt_succ _)) _ _

theorem mask_lt (w k : ℕ) : mask w k < 2^w :=
  Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem and_mask {x : ℕ} (k : ℕ) (hx : x < 2^w) :
    (x &&& mask w k) = 2^k*(x >>> k) := by
  rw [Nat.shiftRight_eq_div_pow]
  rcases Nat.le_total k w with hk|hk
  · have hp : 2^(w-k)*2^k=2^w := by rw [←Nat.pow_add,Nat.sub_add_cancel hk]
    have hm : mask w k = 2^k*(2^(w-k)-1) := by
      rw [mask,Nat.mul_sub,Nat.mul_comm (2^k),hp,Nat.mul_one]
    have hn : 0 < 2^k := Nat.pow_pos (by decide)
    have hd : x / 2^k < 2^(w-k) := (Nat.div_lt_iff_lt_mul hn).mpr (hp.symm ▸ hx)
    have h := Nat.mod_add_div (x &&& mask w k) (2^k)
    rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,hm,Nat.mul_mod_right,Nat.and_zero,
      Nat.zero_add,Nat.mul_div_cancel_left _ hn,Nat.and_two_pow_sub_one_of_lt_two_pow hd] at h
    rw [hm]
    exact h.symm
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [mask,Nat.sub_eq_zero_of_le hp,Nat.and_zero,Nat.div_eq_of_lt (hx.trans_le hp),Nat.mul_zero]

theorem pack_shiftRight (k : ℕ) (hx : ∀ i < n, x i < 2^w) :
    pack w n (fun i => x i >>> k) = (pack w n x &&& pack w n (fun _ => mask w k)) >>> k := by
  rw [← pack_and hx (fun _ _ => mask_lt w k),
    pack_congr (y:=fun i => 2^k*(x i >>> k)) (fun i hi => and_mask k (hx i hi)),
    pack_mul w n (2^k) (fun i => x i >>> k),Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

#print axioms pack_and
#print axioms pack_shiftRight
end AppendixE.Bit
