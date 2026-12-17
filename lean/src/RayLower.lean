import RayValue
import RayKnots

/-! Two adjacent observations on a chart give a certified chord.
Only signed orientation, key identity and the two bracket tests are
needed when applying a proposed hint. No optimal placement or
ordering of the complete chart is needed. -/
namespace RayFloor
open Hint

theorem mix_le {k l r x y L R a b : ℕ} (h : L < R)
    (hp : S*y ≤ x*R) (hq : L*x ≤ S*y)
    (ha : (a:ℚ) ≤ value k l r S L) (hb : (b:ℚ) ≤ value k l r S R) :
    (mix x y L R a b:ℚ) ≤ value k l r x y := by
  let p := x*R-S*y
  let q := S*y-L*x
  let D := S*(R-L)
  have hs : 0 < S := by decide
  have hd : 0 < (D:ℚ) := by exact_mod_cast Nat.mul_pos hs (Nat.sub_pos_of_lt h)
  have ex : (p:ℚ)*S + (q:ℚ)*S = (D:ℚ)*x := by
    unfold p q D
    rw [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_mul S (R-L), Nat.cast_sub h.le]
    push_cast
    ring
  have ey : (p:ℚ)*L + (q:ℚ)*R = (D:ℚ)*y := by
    unfold p q D
    rw [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_mul S (R-L), Nat.cast_sub h.le]
    push_cast
    ring
  apply (floor_fraction (p*a+q*b) D).1.trans
  rw [div_le_iff₀ hd, mul_comm (value _ _ _ _ _), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans
      (value_blend (by positivity) (by positivity) ex ey)

theorem chart_le {k l r : ℕ} (hk : 72 ≤ k) (hu : k < 160)
    (hl : l < 2) (hr : r < 2) (x y i : ℕ) :
    (chart k l r x y i:ℚ) ≤ value k l r x y := by
  unfold chart
  split
  next h =>
    simp only [admissible, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hi,hL⟩,hR⟩,h⟩,hp⟩,hq⟩ := h
    rw [correct (by omega) hL hl hr, correct hi hR hl hr]
    exact mix_le h hp hq (exactCost_le hk hu hl hr _ _) (exactCost_le hk hu hl hr _ _)
  next => exact_mod_cast value_nonneg k l r x y

theorem lowerNat_le {k l r : ℕ} (hk : 72 ≤ k) (hu : k < 160)
    (hl : l < 2) (hr : r < 2) (x y b : ℕ) :
    (lowerNat k l r x y b:ℚ) ≤ value k l r x y := by
  unfold lowerNat
  split
  · exact_mod_cast value_nonneg k l r x y
  split
  · exact exactCost_le hk hu hl hr x y
  split
  · rw [← value_symm k l r x y]
    exact chart_le hk hu hr hl y x _
  · exact chart_le hk hu hl hr x y _

theorem lower_le {k l r : ℕ} (hk : 72 ≤ k) (hu : k < 160)
    (hl : l < 2) (hr : r < 2) (x y b : ℕ) :
    (lower k l r x y b:ℚ) ≤ value k l r x y := by
  rw [lower, Int.cast_natCast]
  exact lowerNat_le hk hu hl hr x y b

#print axioms lower_le
end RayFloor
