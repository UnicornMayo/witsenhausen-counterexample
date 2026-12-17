import PackedLane
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Packed convolution

Multiplication of two packed naturals yields all convolution coefficients
that fit in their lanes, up to the first carry. In particular the last
requested coefficient is a dot product if one row is reversed.
-/

namespace PackedNat
open Finset

def conv (w x y i : Nat) :=
  ∑ j ∈ range (i+1), lane w x j * lane w y (i-j)

@[simp] theorem conv_zero (w x y : Nat) :
    conv w x y 0 = lane w y 0 * lane w x 0 := by
  simp [conv, Nat.mul_comm]

theorem conv_succ (w x y i : Nat) :
    conv w x y (i+1) =
      lane w y (i+1) * lane w x 0 + conv w (x/2^w) y i := by
  unfold conv
  rw [sum_range_succ', Nat.add_comm, Nat.sub_zero, Nat.mul_comm (lane w x 0)]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [lane_succ, Nat.add_sub_add_right]

private theorem split_mul (w x y : Nat) :
    x*y = y * lane w x 0 + 2^w*((x/2^w)*y) := by
  rw [lane_zero]
  calc
    _ = (x%2^w+2^w*(x/2^w))*y := by rw [Nat.mod_add_div]
    _ = _ := by ring

theorem lane_base_zero (w x : Nat) : lane w (2^w*x) 0 = 0 := by
  rw [lane_zero, Nat.mul_mod_right]

theorem lane_base_succ (w x i : Nat) : lane w (2^w*x) (i+1) = lane w x i := by
  rw [lane_succ, Nat.mul_div_cancel_left _ (Nat.two_pow_pos w)]

variable {w n x y i X Y : Nat}

theorem lane_conv (hi : i < n) (h : ∀ j < n, conv w x y j < 2^w) :
    lane w (x*y) i = conv w x y i := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have ht (j : Nat) (hj : j < n) : conv w (x/2^w) y j < 2^w := by
      have h' := h (j+1) (by omega)
      rw [conv_succ] at h'
      omega
    have he (j : Nat) (hj : j < n+1) :
        lane w y j * lane w x 0 + lane w (2^w*((x/2^w)*y)) j = conv w x y j := by
      cases j with
      | zero => rw [lane_base_zero, Nat.add_zero, conv_zero]
      | succ j => rw [lane_base_succ, conv_succ, ih (by omega) ht]
    rw [split_mul w x y, lane_mul_add hi, he i hi]
    exact fun j hj => (he j hj).trans_lt (h j hj)

theorem conv_bound (hi : i < n) (hx : ∀ j < n, lane w x j ≤ X)
    (hy : ∀ j < n, lane w y j ≤ Y) :
    conv w x y i ≤ (i+1)*(X*Y) := by
  induction i generalizing n x with
  | zero =>
    rw [conv_zero, Nat.one_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (hx _ hi) (hy _ hi)
  | succ i ih =>
    have ht (j : Nat) (hj : j < n-1) : lane w (x / 2^w) j ≤ X := by
      rw [← lane_succ]
      exact hx _ (by omega)
    have hh := ih (n := n-1) (by omega) ht (fun j hj => hy j (by omega))
    rw [conv_succ, Nat.succ_mul (i+1), Nat.add_comm (lane w y _ * _), Nat.mul_comm (lane w y _)]
    exact Nat.add_le_add hh (Nat.mul_le_mul (hx 0 (by omega)) (hy _ hi))

theorem lane_dot (_hw : 0 < w) (hn : 0 < n)
    (hx : ∀ j < n, lane w x j ≤ X) (hy : ∀ j < n, lane w y j ≤ Y)
    (h : n*(X*Y) < 2^w) :
    lane w (x*y) (n-1) = ∑ j ∈ range n, lane w x j * lane w y (n-1-j) := by
  have hc (j : Nat) (hj : j < n) : conv w x y j < 2^w :=
    Nat.lt_of_le_of_lt ((conv_bound hj hx hy).trans (Nat.mul_le_mul_right _ hj)) h
  rw [lane_conv (show n-1 < n by omega) hc]
  unfold conv
  rw [Nat.sub_add_cancel hn]

end PackedNat

