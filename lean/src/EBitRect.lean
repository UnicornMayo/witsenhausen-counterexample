import EBitFast

/-! Recenter a rectangular coefficient window. Discarded columns
are zero, so the original row stride is preserved. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 1350000

def rect (w W b h : ℕ) (x : ℕ → ℕ → ℕ) :=
  pack (w*W) h (fun j => pack w b (fun i => x i j))

def crop (w m n v : ℕ) :=
  (v >>> (w*(m+(4*m+1)*n))) &&& lanes (w*(4*m+1)) (2*n+1) (2^(w*(2*m+1))-1)

theorem shifted_mask (v z k : ℕ) :
    (v &&& (2^k*z)) = 2^k*((v >>> k) &&& z) := by
  have h := Nat.mod_add_div (v &&& (2^k*z)) (2^k)
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.mul_mod_right,Nat.and_zero,
    Nat.zero_add,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at h
  rw [Nat.shiftRight_eq_div_pow]
  exact h.symm

theorem shift_mask (v z k : ℕ) :
    ((v >>> k) &&& z) = (v &&& (2^k*z)) >>> k := by
  rw [shifted_mask]
  exact (Nat.shiftRight_eq_div_pow _ k |>.trans
    (Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)))).symm

theorem and_trim {z w : ℕ} (hz : z < 2^w) (v : ℕ) :
    (v &&& z) = (v % 2^w &&& z) := by
  rw [←Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,Nat.and_comm (2^w-1),
    Nat.and_two_pow_sub_one_of_lt_two_pow hz]

theorem pack_filter {w N a b z : ℕ} {x : ℕ → ℕ} (hx : ∀ i < N, x i < 2^w)
    (hz : z < 2^w) (hab : a+b ≤ N) :
    ((pack w N x >>> (w*a)) &&& lanes w b z) = pack w b (fun i => x (a+i) &&& z) := by
  have hu : ∀ i < b, x (a+i)<2^w := fun i hi => hx _ (by omega)
  rw [←pack_const,pack_and hu (fun _ _ => hz),
    and_trim (pack_lt (n:=b) (x:=fun _ => z) (fun _ _ => hz)) (pack w N x >>> (w*a)),
    ←Nat.and_two_pow_sub_one_eq_mod,pack_window hx hab]

theorem row_mask_lt {W a b : ℕ} (w : ℕ) (hab : a+b ≤ W) :
    2^(w*a)*(2^(w*b)-1) < 2^(w*W) := by
  have h₁ := Nat.sub_lt (Nat.pow_pos (a:=2) (n:=w*b) (by decide)) (by decide : 0 < 1)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ (Nat.pow_pos (by decide : 0 < 2)))
  rw [←Nat.pow_add,←Nat.mul_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hab)

/-- Rectangles of any width, height, offset and row stride. -/
theorem rect_window {w W H a b c d : ℕ} {x : ℕ → ℕ → ℕ}
    (hx : ∀ i < W, ∀ j < H, x i j < 2^w) (hab : a+b ≤ W) (hcd : c+d ≤ H) :
    ((rect w W W H x >>> (w*(a+W*c))) &&& lanes (w*W) d (2^(w*b)-1)) =
      rect w W b d (fun i j => x (a+i) (c+j)) := by
  let y j := pack w W (fun i => x i j)
  have hy : ∀ j < H, y j < 2^(w*W) := fun j hj => pack_lt fun i hi => hx i hi j hj
  have hidx : w*(a+W*c) = w*W*c+w*a := by rw [Nat.mul_add,Nat.mul_assoc,Nat.add_comm]
  rw [hidx,Nat.shiftRight_add,shift_mask,←pack_const,
    ←pack_mul,pack_const]
  change (((pack (w*W) H y >>> (w*W*c)) &&& lanes _ d _) >>> (w*a)) = _
  rw [pack_filter hy (row_mask_lt w hab) hcd]
  have hrow (j : ℕ) (hj : j<d) :
      (y (c+j) &&& 2^(w*a)*(2^(w*b)-1)) =
      2^(w*a)*pack w b (fun i => x (a+i) (c+j)) := by
    have hp : ∀ i<W, x i (c+j)<2^w := fun i hi => hx i hi (c+j) (by omega)
    unfold y
    rw [shifted_mask, pack_window (x:=fun i => x i (c+j)) hp hab]
  rw [pack_congr hrow,
    pack_mul (w*W) d (2^(w*a)) (fun j => pack w b (fun i => x (a+i) (c+j))),
    Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rfl

theorem rect_crop {w m n : ℕ} {x : ℕ → ℕ → ℕ}
    (hx : ∀ i < 4*m+1, ∀ j < 4*n+1, x i j < 2^w) :
    crop w m n (rect w (4*m+1) (4*m+1) (4*n+1) x) =
      rect w (4*m+1) (2*m+1) (2*n+1) (fun i j => x (m+i) (n+j)) :=
  rect_window hx (by omega : m+(2*m+1) ≤ 4*m+1) (by omega : n+(2*n+1) ≤ 4*n+1)

#print axioms rect_window
#print axioms rect_crop
end AppendixE.Bit
