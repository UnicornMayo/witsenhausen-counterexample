import BControl
noncomputable section
namespace AppendixD.Tilt
open Real MeasureTheory Set
def value : List ℝ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c::l, n, x => c*x^n + value l (n+1) x
def primitive : List ℝ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c::l, n, x => c/(n+1:ℝ)*x^(n+1) + primitive l (n+1) x

theorem diff (l : List ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive l n) (value l n x) x := by
  induction l generalizing n with
  | nil => exact hasDerivAt_const _ _
  | cons c l ih =>
    have h : HasDerivAt (fun z : ℝ => c/(n+1:ℝ)*z^(n+1)) (c*x^n) x :=
      (((hasDerivAt_id' x).pow (n+1)).const_mul (c/(n+1:ℝ))).congr_deriv (by
        simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        field_simp)
    exact h.add (ih (n+1))

theorem fc (l : List ℝ) (n : ℕ) : Continuous (value l n) := by
  induction l generalizing n with
  | nil => exact continuous_const
  | cons c l ih => exact (continuous_const.mul (continuous_id'.pow n)).add (ih (n+1))

theorem eval_int {a b : ℝ} {f : ℝ → ℝ} (l : List ℝ)
    (he : ∀ x, f x = value l 0 x) (hab : a ≤ b) :
    (∫ x in Icc a b, f x) = primitive l 0 b - primitive l 0 a := by
  rw [funext he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => diff l 0 z)
    ((fc l 0).intervalIntegrable _ _)
end AppendixD.Tilt
