import FastSamples
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact conversion between the rational damping correction and integer
coordinates. The support of the common rounding draw has width 1/20. -/
namespace SampleNat

lemma w_pos {k : ℕ} (hk : 72 ≤ k) : 0 < w k := by
  unfold w
  have : 0 < k-1 := by omega
  positivity

lemma den_pos {k : ℕ} (hk : 72 ≤ k) : 0 < den k := by
  have := w_pos hk
  unfold den
  positivity

lemma sqDiff_eq (a b : ℕ) : (sqDiff a b:ℚ) = ((a:ℚ)-b)^2 := by
  have h : 2*a*b ≤ a*a+b*b := by
    have h' : 2*(a:ℚ)*b ≤ a*a+b*b := by nlinarith [sq_nonneg ((a:ℚ)-b)]
    exact_mod_cast h'
  unfold sqDiff
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma slope_pair {u v : ℚ} (hu : 0 < u) (huv : u ≤ v) :
    max (BinaryBox.slope (u/20)) (BinaryBox.slope (v/20)) =
      max (1+40/u) (v/80-40/v) := by
  have hv : 0 < v := hu.trans_le huv
  have h : 40/v ≤ 40/u := div_le_div_of_nonneg_left (by norm_num) hu huv
  unfold BinaryBox.slope
  rw [show 2/(u/20) = 40/u by ring, show 2/(v/20) = 40/v by ring,
    show u/20/4 = u/80 by ring, show v/20/4 = v/80 by ring]
  apply le_antisymm
  · refine max_le (max_le (le_max_left _ _) ?_) (max_le ?_ (le_max_right _ _))
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

lemma slope_eq {k : ℕ} (hk : 72 ≤ k) :
    max (BinaryBox.slope ((k:ℚ)/20 - 1/20)) (BinaryBox.slope ((k:ℚ)/20 + 1/20)) =
      (r k:ℚ)/w k := by
  have hp : (72:ℚ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k:ℚ)-1 := by linarith
  have h2 : 0 < (k:ℚ)+1 := by linarith
  have hh : 3200 ≤ (k+1)*(k+1) := by
    have h : (3200:ℚ) ≤ ((k:ℚ)+1)*((k:ℚ)+1) := by nlinarith
    exact_mod_cast h
  rw [← sub_div, ← add_div, slope_pair h1 (by linarith)]
  unfold r w
  rw [Nat.cast_max, ← max_div_div_right (by positivity)]
  simp only [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_sub (show 1 ≤ k by omega)]
  push_cast
  congr 1 <;> field_simp <;> ring

end SampleNat
