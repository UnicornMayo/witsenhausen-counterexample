import RayMath
import RayFloor
import WordSound

namespace RayFloor
open Finset SampleNat

def coeff (k l q : ℕ) := Packed.get (77+65*(k-72)+q) l

def spot (k l r x y q : ℕ) : ℚ :=
  H ((x:ℚ)*coeff k l q) ((y:ℚ)*coeff k r (64-q))

/-- Unfloored harmonic sum with the two label channels l and r. -/
def value (k l r x y : ℕ) : ℚ := ∑ q ∈ range 65, spot k l r x y q

theorem value_nonneg (k l r x y : ℕ) : 0 ≤ value k l r x y := by
  apply sum_nonneg
  intro q _
  unfold spot H
  positivity

theorem value_symm (k l r x y : ℕ) : value k r l y x = value k l r x y := by
  unfold value
  rw [← sum_range_reflect (spot k r l y x) 65]
  apply sum_congr rfl
  intro q hq
  have h : q < 65 := mem_range.mp hq
  change spot k r l y x (64-q) = _
  unfold spot H
  rw [show 64-(64-q) = q by omega, mul_comm ((y:ℚ)*coeff k r (64-q)),
      add_comm ((y:ℚ)*coeff k r (64-q))]

theorem value_blend {k l r a b c d x y : ℕ} {p q D : ℚ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ex : p*a+q*c = D*x) (ey : p*b+q*d = D*y) :
    p*value k l r a b + q*value k l r c d ≤ D*value k l r x y := by
  simp only [value, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold spot
  apply harmonic_blend (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hp hq
  · rw [← mul_assoc, ← mul_assoc, ← add_mul, ex, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, ← add_mul, ey, mul_assoc]

private def accumFn (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumFn f n + f n

private theorem accumFn_eq (f : ℕ → ℕ) (n : ℕ) :
    accumFn f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumFn]
  | succ n ih => rw [sum_range_succ, accumFn, ih]

set_option maxRecDepth 4096 in
theorem sum65_eq (f : ℕ → ℕ) : sum65 f = ∑ i ∈ range 65, f i := by
  rw [← accumFn_eq]
  rfl

private theorem spot_bound (k l r x y q : ℕ) (hq : q < 65) :
    let u := (term (77+65*(k-72)) l r x y q:ℚ)
    u ≤ spot k l r x y q ∧ spot k l r x y q ≤ u+1 := by
  let a := x*coeff k l q
  let b := y*coeff k r (64-q)
  have he : term (77+65*(k-72)) l r x y q = (a*b)/(a+b) := by
    unfold a b coeff
    rw [show 77+65*(k-72)+(64-q) = 77+65*(k-72)+64-q by omega]
    rfl
  rw [he]
  have hh := floor_fraction (a*b) (a+b)
  rw [Nat.cast_mul, Nat.cast_add] at hh
  dsimp only [a,b] at hh
  rw [Nat.cast_mul, Nat.cast_mul] at hh
  exact hh

theorem credit_bounds (k n m x y : ℕ) :
    (credit k n m x y:ℚ) ≤ value k (channel n) (channel m) x y ∧
    value k (channel n) (channel m) x y ≤ (credit k n m x y:ℚ) + 65 := by
  rw [credit_def, sum65_eq, Nat.cast_sum]
  refine ⟨sum_le_sum (fun q hq => (spot_bound _ _ _ _ _ q (mem_range.mp hq)).1),?_⟩
  have h := sum_le_sum (s:=range 65) (fun q hq =>
    (spot_bound k (channel n) (channel m) x y q (mem_range.mp hq)).2)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  exact h

theorem channel_label {l : ℕ} (hl : l < 2) : channel (label l) = l := by
  change (if 25*l < 25 then 0 else 1) = l
  split <;> omega

theorem exactCost_le {k l r : ℕ} (hk : 72 ≤ k) (hu : k < 160) (hl : l < 2)
    (hr : r < 2) (x y : ℕ) : (exactCost k l r x y:ℚ) ≤ value k l r x y := by
  rw [exactCost, wordCredit_eq _ _ _ _ _ hk hu]
  have h := (credit_bounds k (label l) (label r) x y).1
  rw [channel_label hl, channel_label hr] at h
  exact h

end RayFloor
