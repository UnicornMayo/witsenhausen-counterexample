import SourceBox
import TiltWeight
import Mathlib.Tactic

/- The source in units of one standard deviation. The common 1/√(2π)
normalizer is restored when converting the boxes into integer floors. -/

noncomputable section
namespace SourceBox
open Real MeasureTheory intervalIntegral

def G (j : ℤ) : ℝ :=
  if j < 0 then -(∫ t in (0:ℝ)..(j.natAbs:ℝ)/2000, exp (-(t^2)/2))
  else ∫ t in (0:ℝ)..(j.natAbs:ℝ)/2000, exp (-(t^2)/2)

def F (j : ℤ) : ℝ := exp (-(((j.natAbs:ℝ)/2000)^2/2))

def realHalf (i b : ℤ) : ℝ :=
  let j := 5*i
  let k := j+5*b
  (((1+i*b)*b:ℤ):ℝ) * (G k - G j) + 400 * (F k - F j)

def realHat (i : ℕ) : ℝ := realHalf i (-1) + if i < 1600 then realHalf i 1 else 0

def realWeight (i n : ℕ) : ℝ := G (right i n) - G (left i n)

lemma G_eq (j : ℤ) : G j = ∫ t in (0:ℝ)..(j:ℝ)/2000, Tilt.core t := by
  unfold G
  split
  · rename_i hj
    have hj' : (j.natAbs:ℝ) = -(j:ℝ) := by rw [← Int.cast_natCast, show (j.natAbs:ℤ) = -j by omega, Int.cast_neg]
    rw [hj', neg_div]
    have he := intervalIntegral.integral_comp_neg (a:=0) (b:=-((j:ℝ)/2000)) Tilt.core
    simp only [neg_zero, neg_neg, Tilt.core, neg_sq] at he
    rw [he, intervalIntegral.integral_symm, neg_neg]
    rfl
  · rename_i hj
    have hj' : (j.natAbs:ℝ) = (j:ℝ) := by rw [← Int.cast_natCast, show (j.natAbs:ℤ) = j by omega]
    rw [hj']
    rfl

lemma F_eq (j : ℤ) : F j = Tilt.core ((j:ℝ)/2000) := by
  have hj : ((j.natAbs:ℝ))^2 = (j:ℝ)^2 := by
    rcases le_total j 0 with h|h
    · rw [show (j.natAbs:ℝ) = -(j:ℝ) by rw [← Int.cast_natCast, show (j.natAbs:ℤ) = -j by omega, Int.cast_neg], neg_sq]
    · rw [show (j.natAbs:ℝ) = (j:ℝ) by rw [← Int.cast_natCast, show (j.natAbs:ℤ) = j by omega]]
  simp only [F, Tilt.core, div_pow, hj, neg_div]

lemma G_diff (j k : ℤ) :
    G k - G j = ∫ t in (j:ℝ)/2000..(k:ℝ)/2000, Tilt.core t := by
  rw [G_eq, G_eq, intervalIntegral.integral_interval_sub_left
    (Tilt.core_cont.intervalIntegrable _ _) (Tilt.core_cont.intervalIntegrable _ _)]

lemma core_deriv (x : ℝ) : HasDerivAt Tilt.core (-(x * Tilt.core x)) x := by
  have he := ((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp
  unfold Tilt.core
  convert he using 1 <;> norm_num [Pi.neg_apply, Pi.pow_apply]; ring

lemma F_diff (j k : ℤ) :
    F k - F j = ∫ t in (j:ℝ)/2000..(k:ℝ)/2000, -(t * Tilt.core t) := by
  rw [F_eq, F_eq]
  exact (integral_eq_sub_of_hasDerivAt (fun t _ => core_deriv t)
    ((continuous_id'.mul Tilt.core_cont).neg.intervalIntegrable _ _)).symm

theorem realWeight_eq (i n : ℕ) : realWeight i n =
    Tilt.mass ((i:ℝ)/100) (Tilt.vertexRadius (decide (n < 25)) (Grid.mark n)) := by
  unfold realWeight Tilt.mass
  rw [G_diff]
  have hl : (left i n:ℝ)/2000 =
      (i:ℝ)/100 - Tilt.vertexRadius (decide (n < 25)) (Grid.mark n) := by
    by_cases h : n < 25 <;> simp [left, Tilt.vertexRadius, h] <;> ring
  have hr : (right i n:ℝ)/2000 =
      (i:ℝ)/100 + Tilt.vertexRadius (decide (n < 25)) (Grid.mark n) := by
    by_cases h : n < 25 <;> simp [right, Tilt.vertexRadius, h] <;> ring
  rw [hl, hr]


theorem realHalf_eq (i b : ℤ) :
    realHalf i b = ∫ t in ((i:ℝ)/400)..(((i:ℝ)+b)/400),
      ((((1+i*b)*b:ℤ):ℝ) - 400*t) * Tilt.core t := by
  unfold realHalf
  dsimp only
  rw [G_diff, F_diff]
  have hl : ((5*i:ℤ):ℝ)/2000 = (i:ℝ)/400 := by push_cast; ring
  have hr : ((5*i+5*b:ℤ):ℝ)/2000 = ((i:ℝ)+b)/400 := by push_cast; ring
  rw [hl, hr, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add
    (f:=fun t => (((1+i*b)*b:ℤ):ℝ) * Tilt.core t)
    (g:=fun t => 400 * -(t * Tilt.core t))
    ((continuous_const.mul Tilt.core_cont).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id'.mul Tilt.core_cont).neg).intervalIntegrable _ _)]
  exact integral_congr fun t _ => by ring

def tentCore (i : ℤ) (t : ℝ) := max (1 - |400*t-(i:ℝ)|) 0 * Tilt.core t

lemma tentCore_cont (i : ℤ) : Continuous (tentCore i) := by
  unfold tentCore
  exact Continuous.mul (by fun_prop) Tilt.core_cont

lemma left_half (i : ℤ) :
    realHalf i (-1) = ∫ t in (((i:ℝ)-1)/400)..((i:ℝ)/400), tentCore i t := by
  rw [realHalf_eq, Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, intervalIntegral.integral_symm,
    ← intervalIntegral.integral_neg]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith)] at ht
  unfold tentCore
  rw [abs_of_nonpos (by linarith [ht.2]), max_eq_left (by linarith [ht.1])]
  push_cast
  ring

lemma right_half (i : ℤ) :
    realHalf i 1 = ∫ t in ((i:ℝ)/400)..(((i:ℝ)+1)/400), tentCore i t := by
  rw [realHalf_eq, Int.cast_one]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith)] at ht
  unfold tentCore
  rw [abs_of_nonneg (by linarith [ht.1]), max_eq_left (by linarith [ht.2])]
  push_cast
  ring

lemma left_margin (i : ℤ) (hi : -1599 ≤ (i:ℝ)) :
    (∫ t in (-4:ℝ)..(((i:ℝ)-1)/400), tentCore i t) = 0 := by
  rw [← intervalIntegral.integral_zero (a:=-4) (b:=((i:ℝ)-1)/400) (μ:=volume)]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith)] at ht
  unfold tentCore
  rw [max_eq_right (by linarith [ht.2, neg_le_abs (400*t-(i:ℝ))]), zero_mul]

lemma right_margin (i : ℤ) (hi : (i:ℝ) ≤ 1599) :
    (∫ t in (((i:ℝ)+1)/400)..(4:ℝ), tentCore i t) = 0 := by
  rw [← intervalIntegral.integral_zero (a:=((i:ℝ)+1)/400) (b:=4) (μ:=volume)]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith)] at ht
  unfold tentCore
  rw [max_eq_right (by linarith [ht.1, le_abs_self (400*t-(i:ℝ))]), zero_mul]

theorem realHat_eq (i : ℕ) (hi : i ≤ 1600) :
    realHat i = ∫ t in (-4:ℝ)..4, tentCore i t := by
  have h (a b : ℝ) := (tentCore_cont i).intervalIntegrable (μ:=volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (h (-4) ((↑(i:ℤ):ℝ)/400)) (h _ 4)]
  unfold realHat
  congr 1
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (h (-4) (((↑(i:ℤ):ℝ)-1)/400)) (h _ _), left_margin _ (by push_cast; linarith), zero_add,
      left_half]
  · split
    · rename_i hi'
      have hu : (↑(i:ℤ):ℝ) ≤ 1599 := by exact_mod_cast (by omega : i ≤ 1599)
      rw [← intervalIntegral.integral_add_adjacent_intervals (h _ (((↑(i:ℤ):ℝ)+1)/400))
        (h _ 4), right_margin _ hu, add_zero, right_half]
    · have he : i = 1600 := by omega
      subst i
      norm_num



theorem realHat_signed (i : ℤ) (hi : i.natAbs ≤ 1600) :
    realHat i.natAbs = ∫ t in (-4:ℝ)..4, tentCore i t := by
  rw [realHat_eq _ hi]
  by_cases h : i < 0
  · rw [show (i.natAbs:ℤ) = -i by omega,
      ← show -(4:ℝ) = -4 by rfl]
    have he := intervalIntegral.integral_comp_neg (a:=(-4:ℝ)) (b:=4) (tentCore i)
    rw [neg_neg] at he
    rw [← he]
    apply integral_congr
    intro t _
    have hh : |400*t-(-i:ℤ)| = |400*(-t)-(i:ℝ)| := by
      rw [← abs_neg (400*(-t)-(i:ℝ))]
      push_cast
      congr 1
      ring
    simp only [tentCore, Tilt.core, neg_sq, hh]
  · rw [show (i.natAbs:ℤ) = i by omega]

end SourceBox
