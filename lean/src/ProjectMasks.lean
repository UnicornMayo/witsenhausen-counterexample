import ProjectSIMD
import PackedMask

/-!
# Packed comparisons on an arbitrary interval of labels

The operands are words of 38 unsigned 64-bit lanes. The top bit of
each lane is reserved for comparison. Selecting the top bits of the
relevant interval turns a conjunction into a single equality of naturals.
-/

namespace Project
open PackedNat
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {j n0 n1 x y z M : Nat}

lemma unit_eq : unit38 = ones 64 38 := by decide +kernel

lemma copies_lane (hj : j < 38) (hx : x < 2^64) : lane 64 (copies x) j = x :=
  by
    unfold copies
    rw [unit_eq]
    exact lane_broadcast (by decide) hj hx

lemma flag_lane (hj : j < 38) : lane 64 flag j = 2^63 :=
  copies_lane hj (by decide)

lemma mask_lane (hj : j < 38) (hl : n0 ≤ j) (hr : j ≤ n1) :
    lane 64 (mask n0 n1) j = 2^63 := by
  change lane 64 ((flag % span 64 (n1+1-n0)) <<< (64*n0)) j = _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [lane_eq,Nat.shiftLeft_eq,Nat.pow_mul,Nat.pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),← lane_eq,lane_clip (by omega)]
  exact flag_lane (by omega)

lemma minus_lane (hj : j < 38) (hx : ∀ k < 38, lane 64 x k < 2^63)
    (hy : ∀ k < 38, lane 64 y k < 2^63) :
    lane 64 (minus x y) j = lane 64 x j + 2^63 - lane 64 y j := by
  have h (k : Nat) (hk : k < 38) : lane 64 (x+flag) k = lane 64 x k + 2^63 := by
    rw [lane_add hk,flag_lane hk]
    intro m hm
    rw [flag_lane hm]
    have := hx m hm
    omega
  have hv : 0 < span 64 38 := by rw [span_eq]; exact Nat.pow_pos (by decide)
  change lane 64 (x + flag - y % span 64 38) j = _
  rw [lane_sub hj (Nat.mod_lt _ hv),h j hj,lane_clip hj]
  intro k hk
  rw [h k hk,lane_clip hk]; have := hy k hk; omega

lemma comparison (hj : j < 38) (hx : ∀ k < 38, lane 64 x k < 2^63)
    (hy : ∀ k < 38, lane 64 y k < 2^63) (h : 2^63 ≤ lane 64 (minus x y) j) :
    lane 64 y j ≤ lane 64 x j := by
  rw [minus_lane hj hx hy] at h
  omega

lemma and_extract (h : 2^63 ≤ lane 64 (x &&& y) j) :
    2^63 ≤ lane 64 x j ∧ 2^63 ≤ lane 64 y j := by
  rw [lane_and] at h
  exact ⟨h.trans Nat.and_le_left,h.trans Nat.and_le_right⟩

lemma flags_set (hj : j < 38) (hl : n0 ≤ j) (hr : j ≤ n1)
    (h : Nat.beq (Nat.land x (mask n0 n1)) (mask n0 n1) = true) :
    2^63 ≤ lane 64 x j := by
  have he : (x &&& mask n0 n1) = mask n0 n1 := Nat.eq_of_beq_eq_true h
  exact (and_extract (x:=x) (y:=mask n0 n1) (j:=j) (by rw [he,mask_lane hj hl hr])).1

end Project
