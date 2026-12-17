import Mathlib.Tactic.Ring

/-!
# Packed natural-number arithmetic

A nonnegative integer x represents n lanes of w bits, least significant
lane first. The lane formulas below are statements about the ordinary
natural-number operators used by the Lean kernel. No storage invariant
on bits above the observed lanes is imposed except where stated.
-/

namespace PackedNat

/-- The first n lanes occupy the bits below this power of two.
Using a shift avoids reducing a large exponent by recursion. -/
def span (w n : Nat) := Nat.shiftLeft 1 (w*n)

def lane (w x i : Nat) := (x >>> (w*i)) % 2^w

theorem span_eq (w n : Nat) : span w n = (2^w)^n := by
  simp [span, Nat.shiftLeft_eq, Nat.pow_mul]

theorem lane_eq (w x i : Nat) : lane w x i = x / (2^w)^i % 2^w := by
  rw [lane, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem lane_lt (w x i : Nat) : lane w x i < 2^w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem lane_zero (w x : Nat) : lane w x 0 = x % 2^w := by
  simp [lane]

theorem lane_succ (w x i : Nat) :
    lane w x (i+1) = lane w (x / 2^w) i := by
  rw [lane_eq, lane_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2^w) ((2^w)^i)]

theorem lane_and (w x y i : Nat) :
    lane w (x &&& y) i = (lane w x i &&& lane w y i) := by
  rw [lane, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rfl

theorem lane_or (w x y i : Nat) :
    lane w (x ||| y) i = (lane w x i ||| lane w y i) := by
  rw [lane, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]
  rfl

theorem lane_xor (w x y i : Nat) :
    lane w (x ^^^ y) i = (lane w x i ^^^ lane w y i) := by
  rw [lane, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  rfl

variable {w n x y i a : Nat}

theorem lane_clip (hi : i < n) : lane w (x % span w n) i = lane w x i := by
  rw [lane_eq, lane_eq, span_eq]
  have he : (2^w)^n = (2^w)^i * (2^w)^(n-i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hi.le]
  rw [he, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.div_pow_of_pos _ _ (show 0 < n-i by omega))

private theorem split_mul_add (w x y a : Nat) :
    x*a+y = (x%2^w*a+y%2^w) + 2^w*(x/2^w*a+y/2^w) := by
  calc
    _ = (x%2^w+2^w*(x/2^w))*a + (y%2^w+2^w*(y/2^w)) := by
      rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by ring

/-- Fused scalar multiplication and addition, with no carry between lanes. -/
theorem lane_mul_add (hi : i < n)
    (h : ∀ j < n, lane w x j * a + lane w y j < 2^w) :
    lane w (x*a+y) i = lane w x i * a + lane w y i := by
  induction i generalizing n x y with
  | zero =>
    have h₀ := h 0 hi
    simp only [lane_zero] at *
    rw [split_mul_add w, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
  | succ i ih =>
    have h₀ := h 0 (by omega)
    simp only [lane_zero] at h₀
    rw [lane_succ, lane_succ, lane_succ, split_mul_add w,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h₀, Nat.zero_add]
    apply ih (n := n-1) (by omega)
    intro j hj
    rw [← lane_succ, ← lane_succ]
    exact h _ (by omega)

theorem lane_add (hi : i < n)
    (h : ∀ j < n, lane w x j + lane w y j < 2^w) :
    lane w (x+y) i = lane w x i + lane w y i := by
  simpa using lane_mul_add (x := x) (y := y) (w := w) (a := 1) hi (by simpa using h)

theorem lane_mul (hi : i < n)
    (h : ∀ j < n, lane w x j * a < 2^w) :
    lane w (x*a) i = lane w x i * a := by
  have hz : ∀ j, lane w 0 j = 0 := by simp [lane_eq]
  simpa only [hz, Nat.add_zero] using lane_mul_add (x := x) (y := 0) (w := w) (a := a) hi
    (by simpa only [hz, Nat.add_zero] using h)

theorem lane_shiftLeft (hi : i < n)
    (h : ∀ j < n, lane w x j <<< a < 2^w) :
    lane w (x <<< a) i = lane w x i <<< a := by
  simp only [Nat.shiftLeft_eq] at *
  exact lane_mul hi h

/-- Pointwise comparison implies whole-word comparison if the smaller
operand is confined to the first n lanes. -/
theorem le_of_lanes (hy : y < span w n) (h : ∀ j < n, lane w y j ≤ lane w x j) :
    y ≤ x := by
  induction n generalizing x y with
  | zero =>
    simp only [span_eq, Nat.pow_zero] at hy
    omega
  | succ n ih =>
    have hh : y / 2^w ≤ x / 2^w := by
      apply ih
      · rw [span_eq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
        rwa [span_eq, Nat.pow_succ] at hy
      · intro j hj
        rw [← lane_succ, ← lane_succ]
        exact h _ (by omega)
    have hl := h 0 (by omega)
    simp only [lane_zero] at hl
    have hh' := Nat.add_le_add hl (Nat.mul_le_mul_left (2^w) hh)
    rwa [Nat.mod_add_div, Nat.mod_add_div] at hh'

private theorem split_sub (w : Nat) (h : y ≤ x) (hm : y%2^w ≤ x%2^w) :
    x-y = (x%2^w-y%2^w) + 2^w*(x/2^w-y/2^w) := by
  have hd := Nat.mul_le_mul_left (2^w) (Nat.div_le_div_right (c := 2^w) h)
  rw [Nat.mul_sub]
  have hx := Nat.mod_add_div x (2^w)
  have hy := Nat.mod_add_div y (2^w)
  omega

theorem lane_sub_of_le (hi : i < n) (hle : y ≤ x)
    (h : ∀ j < n, lane w y j ≤ lane w x j) :
    lane w (x-y) i = lane w x i - lane w y i := by
  have h₀ := h 0 (by omega)
  simp only [lane_zero] at h₀
  have hm : x%2^w - y%2^w < 2^w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))
  induction i generalizing n x y with
  | zero =>
    rw [lane_zero, lane_zero, lane_zero, split_sub w hle h₀, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hm]
  | succ i ih =>
    rw [lane_succ, lane_succ, lane_succ, split_sub w hle h₀,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, Nat.zero_add]
    have ht : ∀ j < n-1, lane w (y/2^w) j ≤ lane w (x/2^w) j := by
      intro j hj
      rw [← lane_succ, ← lane_succ]
      exact h _ (by omega)
    apply ih (n := n-1) (by omega) (Nat.div_le_div_right hle) ht
    · simpa only [lane_zero] using ht 0 (by omega)
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem lane_sub (hi : i < n) (hy : y < span w n)
    (h : ∀ j < n, lane w y j ≤ lane w x j) :
    lane w (x-y) i = lane w x i - lane w y i :=
  lane_sub_of_le hi (le_of_lanes hy h) h

end PackedNat

