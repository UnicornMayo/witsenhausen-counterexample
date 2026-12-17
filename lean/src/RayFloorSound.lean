import RayLower

/-! The four-corner test for an affine lower bound. The argument
also covers rectangles with either or both sides reduced to a point.
Only the final return to the 65-term integer sum incurs a floor loss. -/
namespace RayFloor
open SampleNat

def Above (k l r : ℕ) (α β z : ℚ) (x y : ℕ) :=
  α*x+β*y+z ≤ value k l r x y

theorem Above.segment {k l r a b c d x y : ℕ} {α β z p q D : ℚ}
    (h₁ : Above k l r α β z a b) (h₂ : Above k l r α β z c d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 < D) (hs : p+q = D)
    (ex : p*a+q*c = D*x) (ey : p*b+q*d = D*y) : Above k l r α β z x y := by
  apply (mul_le_mul_iff_right₀ hD).mp
  have he : D*(α*x+β*y+z) = p*(α*a+β*b+z) + q*(α*c+β*d+z) := by
    calc
      _ = α*(D*x) + β*(D*y) + D*z := by ring
      _ = _ := by rw [← ex, ← ey, ← hs]; ring
  rw [he]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hp)
    (mul_le_mul_of_nonneg_left h₂ hq)).trans (value_blend hp hq ex ey)

theorem Above.horizontal {k l r x₀ x x₁ y : ℕ} {α β z : ℚ}
    (h₀ : Above k l r α β z x₀ y) (h₁ : Above k l r α β z x₁ y)
    (ha : x₀ ≤ x) (hb : x ≤ x₁) : Above k l r α β z x y := by
  rcases (Nat.le_trans ha hb).eq_or_lt with h|h
  · rw [show x = x₀ by omega]; exact h₀
  · have hp : 0 ≤ (x₁:ℚ)-x := sub_nonneg.mpr (by exact_mod_cast hb)
    have hq : 0 ≤ (x:ℚ)-x₀ := sub_nonneg.mpr (by exact_mod_cast ha)
    have hd : 0 < (x₁:ℚ)-x₀ := sub_pos.mpr (by exact_mod_cast h)
    exact h₀.segment h₁ hp hq hd (by ring) (by ring) (by ring)

theorem Above.vertical {k l r y₀ y y₁ x : ℕ} {α β z : ℚ}
    (h₀ : Above k l r α β z x y₀) (h₁ : Above k l r α β z x y₁)
    (ha : y₀ ≤ y) (hb : y ≤ y₁) : Above k l r α β z x y := by
  rcases (Nat.le_trans ha hb).eq_or_lt with h|h
  · rw [show y = y₀ by omega]; exact h₀
  · have hp : 0 ≤ (y₁:ℚ)-y := sub_nonneg.mpr (by exact_mod_cast hb)
    have hq : 0 ≤ (y:ℚ)-y₀ := sub_nonneg.mpr (by exact_mod_cast ha)
    have hd : 0 < (y₁:ℚ)-y₀ := sub_pos.mpr (by exact_mod_cast h)
    exact h₀.segment h₁ hp hq hd (by ring) (by ring) (by ring)

theorem channel_lt (n : ℕ) : channel n < 2 := by
  unfold channel
  split <;> decide

theorem from_value {k n m x y : ℕ} {w : ℤ}
    (h : (w:ℚ) ≤ value k (channel n) (channel m) x y) :
    w-65 ≤ (credit k n m x y:ℤ) := by
  have hs := h.trans (credit_bounds k n m x y).2
  apply (Int.cast_le (R:=ℚ)).mp
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  linarith only [hs]

theorem point {k n m x y : ℕ} (hk : 72 ≤ k) (hu : k < 160) (b : ℕ) :
    lower k (channel n) (channel m) x y b-65 ≤ (credit k n m x y:ℤ) :=
  from_value (lower_le hk hu (channel_lt n) (channel_lt m) x y b)

theorem at_corner {k l r x y b : ℕ} {α β z : ℤ}
    (hk : 72 ≤ k) (hu : k < 160) (hl : l < 2) (hr : r < 2)
    (h : α*x+β*y+z ≤ lower k l r x y b) : Above k l r α β z x y := by
  apply le_trans _ (lower_le hk hu hl hr x y b)
  have ht := (Int.cast_le (R:=ℚ)).mpr h
  push_cast at ht
  exact ht

theorem corners {k n m x y x0 x1 y0 y1 b00 b01 b10 b11 : ℕ} {α β z : ℤ}
    (hk : 72 ≤ k) (hu : k < 160)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h00 : α*x0+β*y0+z ≤ lower k (channel n) (channel m) x0 y0 b00)
    (h01 : α*x0+β*y1+z ≤ lower k (channel n) (channel m) x0 y1 b01)
    (h10 : α*x1+β*y0+z ≤ lower k (channel n) (channel m) x1 y0 b10)
    (h11 : α*x1+β*y1+z ≤ lower k (channel n) (channel m) x1 y1 b11) :
    α*x+β*y+z-65 ≤ (credit k n m x y:ℤ) := by
  have h₀ := (at_corner hk hu (channel_lt n) (channel_lt m) h00).vertical
    (at_corner hk hu (channel_lt n) (channel_lt m) h01) hy0 hy1
  have h₁ := (at_corner hk hu (channel_lt n) (channel_lt m) h10).vertical
    (at_corner hk hu (channel_lt n) (channel_lt m) h11) hy0 hy1
  apply from_value
  push_cast
  exact h₀.horizontal h₁ hx0 hx1

#print axioms corners
#print axioms point
end RayFloor
