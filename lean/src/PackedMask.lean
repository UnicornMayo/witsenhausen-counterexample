import PackedLane

/-!
# Packed broadcasts, comparisons and selection

Comparisons reserve the high bit of each lane. All arguments and results
are ordinary natural numbers, and lanes above n need not be zero.
-/
namespace PackedNat

def ones (w n : Nat) := (span w n - 1) / (2^w-1)
def broadcast (w n a : Nat) := ones w n * a

variable {w n x y i a m : Nat}

private theorem one_lt_base (hw : 0 < w) : 1 < 2^w :=
  Nat.pow_lt_pow_right (a := 2) (m := 0) (by decide) hw

private theorem ones_aux (hw : 0 < w) (n : Nat) :
    (2^w-1)*ones w n = span w n - 1 ∧
    ones w (n+1) = 1 + 2^w*ones w n := by
  have hB := one_lt_base hw
  induction n with
  | zero =>
    simp only [ones, span_eq, Nat.pow_zero, Nat.sub_self, Nat.zero_div,
      Nat.mul_zero, Nat.add_zero]
    rw [Nat.zero_add, Nat.pow_one]
    exact ⟨trivial, Nat.div_self (by omega)⟩
  | succ n ih =>
    have h (k : Nat) (hh : (2^w-1)*ones w k = span w k - 1) :
        (2^w-1)*(1+2^w*ones w k) = span w (k+1) - 1 := by
      have hp : 0 < (2^w)^k := Nat.pow_pos (by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^w-1) (2^w), hh,
        span_eq, span_eq, Nat.pow_succ, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^w) ((2^w)^k)]
      have hl := Nat.le_mul_of_pos_left (2^w) hp
      omega
    have h₁ := h n ih.1
    rw [← ih.2] at h₁
    have h₂ := h (n+1) h₁
    refine ⟨h₁, ?_⟩
    change (span w (n+1+1)-1)/(2^w-1) = _
    rw [← h₂, Nat.mul_div_cancel_left _ (by omega)]

theorem lane_ones (hw : 0 < w) (hi : i < n) : lane w (ones w n) i = 1 := by
  have hB := one_lt_base hw
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [(ones_aux hw n).2]
    cases i with
    | zero => rw [lane_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
    | succ i =>
      rw [lane_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hB, Nat.zero_add]
      exact ih (by omega)

theorem lane_broadcast (hw : 0 < w) (hi : i < n) (ha : a < 2^w) :
    lane w (broadcast w n a) i = a := by
  unfold broadcast
  rw [lane_mul hi (fun j hj => by rw [lane_ones hw hj, Nat.one_mul]; exact ha),
    lane_ones hw hi, Nat.one_mul]

theorem broadcast_lt (hw : 0 < w) (n : Nat) (ha : a < 2^w) :
    broadcast w n a < span w n := by
  have h := Nat.mul_le_mul_left (ones w n) (show a ≤ 2^w-1 by omega)
  rw [Nat.mul_comm (ones w n) (2^w-1), (ones_aux hw n).1] at h
  have hs : 0 < span w n := by rw [span_eq]; exact Nat.pow_pos (Nat.two_pow_pos _)
  unfold broadcast
  omega

/-- Logical right shift within every lane. -/
def shr (w n x a : Nat) := (x >>> a) &&& broadcast w n (2^(w-a)-1)

theorem lane_shr (hw : 0 < w) (hi : i < n) (ha : a ≤ w) :
    lane w (shr w n x a) i = (lane w x i >>> a) := by
  have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show w-a ≤ w by omega)
  have hp := Nat.two_pow_pos (w-a)
  rw [shr, lane_and, lane_broadcast hw hi (by omega), Nat.and_two_pow_sub_one_eq_mod]
  unfold lane
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.sub_le _ _)), ← Nat.shiftRight_add,
    Nat.add_comm a (w*i), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ a,
    Nat.shiftRight_eq_div_pow _ a]
  have h : 2^w = 2^a * 2^(w-a) := by rw [← Nat.pow_add, Nat.add_sub_of_le ha]
  rw [h, Nat.mod_mul_right_div_self]

/-- A one-bit flag per lane, equal to one when x is at least y. -/
def ge (w n x y : Nat) :=
  shr w n (x + broadcast w n (2^(w-1)) - y % span w n) (w-1)

theorem lane_ge (hw : 0 < w) (hi : i < n)
    (hx : ∀ j < n, lane w x j < 2^(w-1)) (hy : ∀ j < n, lane w y j < 2^(w-1)) :
    lane w (ge w n x y) i = if lane w y i ≤ lane w x i then 1 else 0 := by
  have hB : 2^w = 2^(w-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hw, Nat.pow_succ]
  have hp := Nat.two_pow_pos (w-1)
  have he (j : Nat) (hj : j < n) :
      lane w (x + broadcast w n (2^(w-1))) j = lane w x j + 2^(w-1) := by
    rw [lane_add hj, lane_broadcast hw hj (by omega)]
    intro l hl
    rw [lane_broadcast hw hl (by omega)]
    have := hx l hl
    omega
  have hsub : ∀ j < n, lane w (y % span w n) j ≤ lane w (x + broadcast w n (2^(w-1))) j := by
    intro j hj
    rw [he j hj, lane_clip hj]
    have := hy j hj
    omega
  have hs : 0 < span w n := by rw [span_eq]; exact Nat.pow_pos (Nat.two_pow_pos _)
  rw [ge, lane_shr hw hi (Nat.sub_le _ _), lane_sub hi (Nat.mod_lt _ hs) hsub, he i hi,
    lane_clip hi, Nat.shiftRight_eq_div_pow]
  have h₁ := hx i hi
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- Expand flags to an all-ones mask in each selected lane. -/
def expand (w m : Nat) := m * (2^w-1)

theorem lane_expand (hi : i < n) (hm : ∀ j < n, lane w m j ≤ 1) :
    lane w (expand w m) i = lane w m i * (2^w-1) := by
  apply lane_mul hi
  intro j hj
  have h := Nat.mul_le_mul_right (2^w-1) (hm j hj)
  rw [Nat.one_mul] at h
  have := Nat.two_pow_pos w
  omega

/-- A flag selects x when set, y otherwise. -/
def select (w m x y : Nat) := y ^^^ ((x ^^^ y) &&& expand w m)

theorem lane_select (hi : i < n) (hm : ∀ j < n, lane w m j ≤ 1) :
    lane w (select w m x y) i = if lane w m i = 1 then lane w x i else lane w y i := by
  rw [select, lane_xor, lane_and, lane_expand hi hm]
  split
  · rename_i h
    rw [h, Nat.one_mul, Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt _ _ _), lane_xor,
      Nat.xor_comm (lane w x i), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · have hh := hm i hi
    rw [show lane w m i = 0 by omega, Nat.zero_mul, Nat.and_zero, Nat.xor_zero]

def pmin (w n x y : Nat) := select w (ge w n x y) y x
def pmax (w n x y : Nat) := select w (ge w n x y) x y

theorem lane_pmin (hw : 0 < w) (hi : i < n)
    (hx : ∀ j < n, lane w x j < 2^(w-1)) (hy : ∀ j < n, lane w y j < 2^(w-1)) :
    lane w (pmin w n x y) i = min (lane w x i) (lane w y i) := by
  rw [pmin, lane_select hi (fun j hj => by rw [lane_ge hw hj hx hy]; split <;> omega),
    lane_ge hw hi hx hy]
  by_cases h : lane w y i ≤ lane w x i
  · simp [h]
  · simp [h, Nat.min_eq_left (Nat.le_of_not_ge h)]

theorem lane_pmax (hw : 0 < w) (hi : i < n)
    (hx : ∀ j < n, lane w x j < 2^(w-1)) (hy : ∀ j < n, lane w y j < 2^(w-1)) :
    lane w (pmax w n x y) i = max (lane w x i) (lane w y i) := by
  rw [pmax, lane_select hi (fun j hj => by rw [lane_ge hw hj hx hy]; split <;> omega),
    lane_ge hw hi hx hy]
  by_cases h : lane w y i ≤ lane w x i
  · simp [h]
  · simp [h, Nat.max_eq_right (Nat.le_of_not_ge h)]

end PackedNat

