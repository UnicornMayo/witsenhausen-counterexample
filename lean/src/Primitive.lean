import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Alternating enclosures for the Gaussian primitive. Integration of the
recursion flips the bounds. No monotonicity assumption on term sizes is needed. -/
noncomputable section
namespace AppendixC
open Real MeasureTheory

def primitive (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * x^(2*i+1) / (2^i * (Nat.factorial i:ℝ) * (2*(i:ℝ)+1))

def alt (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * u^i / (Nat.factorial i:ℝ)

lemma alt_succ (n : ℕ) (x : ℝ) :
    alt (n+1) x = 1 - ∫ u in (0:ℝ)..x, alt n u := by
  unfold alt
  rw [Finset.sum_range_succ', intervalIntegral.integral_finsetSum
    (by intro i _; apply Continuous.intervalIntegrable; fun_prop)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
  rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ (-1:ℝ)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma exp_step (x : ℝ) :
    exp (-x) = 1 - ∫ u in (0:ℝ)..x, exp (-u) := by
  rw [intervalIntegral.integral_comp_neg exp, integral_exp, neg_zero, exp_zero]
  ring

theorem alt_bounds (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (Even n → alt n x ≤ exp (-x)) ∧ (Odd n → exp (-x) ≤ alt n x) := by
  induction n generalizing x with
  | zero =>
    simp [alt, (exp_pos (-x)).le]
  | succ n ih =>
    have hc : IntervalIntegrable (alt n) volume 0 x := by
      apply Continuous.intervalIntegrable; unfold alt; fun_prop
    have he : IntervalIntegrable (fun u => exp (-u)) volume 0 x := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [alt_succ, exp_step x]
    constructor
    · intro h
      have ho := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)
      exact sub_le_sub_left (intervalIntegral.integral_mono_on hx he hc
        (fun t ht => (ih t ht.1).2 ho)) 1
    · intro h
      have hev := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)
      exact sub_le_sub_left (intervalIntegral.integral_mono_on hx hc he
        (fun t ht => (ih t ht.1).1 hev)) 1

lemma primitive_eq (n : ℕ) (x : ℝ) :
    primitive n x = ∫ t in (0:ℝ)..x, alt n (t^2/2) := by
  unfold primitive alt
  rw [intervalIntegral.integral_finsetSum
    (by intro i _; apply Continuous.intervalIntegrable; fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [div_pow, ← pow_mul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem gaussian_lower (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : Even n) :
    primitive n x ≤ ∫ t in (0:ℝ)..x, exp (-(t^2)/2) := by
  rw [primitive_eq]
  refine intervalIntegral.integral_mono_on hx ?_ ?_ ?_
  · apply Continuous.intervalIntegrable; unfold alt; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · intro t _
    rw [neg_div]
    exact (alt_bounds n (t^2/2) (by positivity)).1 hn

theorem gaussian_upper (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : Odd n) :
    (∫ t in (0:ℝ)..x, exp (-(t^2)/2)) ≤ primitive n x := by
  rw [primitive_eq]
  refine intervalIntegral.integral_mono_on hx ?_ ?_ ?_
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; unfold alt; fun_prop
  · intro t _
    rw [neg_div]
    exact (alt_bounds n (t^2/2) (by positivity)).2 hn

end AppendixC
