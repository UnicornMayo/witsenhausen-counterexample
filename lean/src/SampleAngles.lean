import SampleSlope

namespace SampleNat

lemma damp_eq {k : ℕ} (hk : 72 ≤ k) (q : ℕ) :
    BinaryBox.damp ((k:ℚ)/20) (((q:ℚ)-32)/12) = (damp k q:ℚ)/den k := by
  have hw := w_pos hk
  have hle : 10*(w k)^2 ≤ 11*(w k+r k)^2 := by
    have hl : (w k)^2 ≤ (w k+r k)^2 :=
      Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    omega
  unfold BinaryBox.damp damp den
  rw [slope_eq hk]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, sqDiff_eq]
  push_cast
  field_simp
  ring

lemma tSq_eq {k : ℕ} (hk : 72 ≤ k) (q : ℕ) :
    ((k:ℚ)/20/2 + ((q:ℚ)-32)/12)^2/2 = (tSq k q:ℚ)/den k := by
  have hw := w_pos hk
  unfold tSq den
  simp only [Nat.cast_mul, Nat.cast_pow, sqDiff_eq]
  push_cast
  field_simp
  ring

lemma num_eq (k : ℕ) : BinaryBox.num ((k:ℚ)/20) = (num k:ℚ) / divisor := by
  unfold BinaryBox.num num divisor
  push_cast
  ring

lemma X_eq {k : ℕ} (hk : 72 ≤ k) (q : ℕ) :
    BinaryBox.damp ((k:ℚ)/20) (((q:ℚ)-32)/12) + ((k:ℚ)/20/2 + ((q:ℚ)-32)/12)^2/2 =
    ((damp k q+tSq k q:ℕ):ℚ)/den k := by
  rw [damp_eq hk, tSq_eq hk, Nat.cast_add, add_div]

lemma Z_eq {k : ℕ} (hk : 72 ≤ k) (q : ℕ) :
    BinaryBox.damp ((k:ℚ)/20) (((q:ℚ)-32)/12) + 5 - ((k:ℚ)/20/2 + ((q:ℚ)-32)/12)^2/2 =
    (((damp k q+5*den k:ℕ):ℚ) - tSq k q)/den k := by
  have hb := den_pos hk
  rw [damp_eq hk, tSq_eq hk]
  push_cast
  field_simp

end SampleNat
