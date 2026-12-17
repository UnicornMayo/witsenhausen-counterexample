import FPostIdentity

/-! F.1 for polynomials. The translated version uses the coordinate
y - sᵢ on each component and a common standard Gaussian for each integral
on the right. -/
noncomputable section
namespace AppendixF.Post
open MeasureTheory AppendixA
set_option maxHeartbeats 1400000

theorem poly_good (P : Polynomial ℝ) (a : ℝ) :
    Good (fun y => P.eval (y-a)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [Polynomial.eval_add]
    exact ihP.add ihQ
  | monomial n r =>
    simp only [Polynomial.eval_monomial]
    exact (Good.const r).mul ((Good.id.sub (Good.const a)).pow n)

theorem dpoly (P : Polynomial ℝ) (a y : ℝ) :
    HasDerivAt (fun x => P.eval (x-a)) (P.derivative.eval (y-a)) y :=
  ((P.hasDerivAt _).comp y ((hasDerivAt_id' y).sub_const a)).congr_deriv (mul_one _)

theorem poly_nice_shift (P : Polynomial ℝ) (a : ℝ) :
    Nice (fun y => P.eval (y-a)) := by
  refine ⟨poly_good P a,fun y => (dpoly P a y).differentiableAt,?_⟩
  rw [show deriv (fun y => P.eval (y-a)) = _ from funext (fun y => (dpoly P a y).deriv)]
  exact poly_good P.derivative a

theorem poly_nice (P : Polynomial ℝ) : Nice (fun y => P.eval y) := by
  simpa only [sub_zero] using poly_nice_shift P 0

variable {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ) (hm : ∀ i, 0 < m i)
include hm

theorem polynomial_identity (P : ι → Polynomial ℝ) :
    let f (i : ι) (y : ℝ) := (P i).eval y
    (∫ y, p m s y * deriv (T m s f) y ^ 2) =
      (∑ i, m i * ∫ y, phi (y-s i) * deriv (f i) y ^ 2) +
      ∫ y, p m s y * (deriv (g m s) y * T m s f y ^ 2 +
        Var m s f y - Var m s (C s f) y) :=
  identity m s hm (fun i => poly_nice (P i))

theorem polynomial_bound_unshifted (P : ι → Polynomial ℝ) :
    let f (i : ι) (y : ℝ) := (P i).eval y
    Integrable (fun y => p m s y * deriv (T m s f) y ^ 2) volume ∧
    (∫ y, p m s y * deriv (T m s f) y ^ 2) ≤
      ∑ i, m i * ((∫ y, phi (y-s i) * deriv (f i) y ^ 2) +
        cD s * ∫ y, phi (y-s i) * f i y ^ 2) :=
  bound m s hm (fun i => poly_nice (P i))

theorem polynomial_bound (P : ι → Polynomial ℝ) :
    let f (i : ι) (y : ℝ) := (P i).eval (y - s i)
    Integrable (fun y => p m s y * deriv (T m s f) y ^ 2) volume ∧
    (∫ y, p m s y * deriv (T m s f) y ^ 2) ≤
      ∑ i, m i * ((∫ y, phi y * deriv (fun x => (P i).eval x) y ^ 2) +
        cD s * ∫ y, phi y * ((P i).eval y)^2) := by
  have h := bound m s hm (fun i => poly_nice_shift (P i) (s i))
  refine ⟨h.1,h.2.trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  have he (y : ℝ) : deriv (fun x => (P i).eval (x - s i)) y =
      deriv (fun x => (P i).eval x) (y - s i) :=
    (dpoly (P i) (s i) y).deriv.trans ((P i).hasDerivAt (y - s i)).deriv.symm
  simp only [he]
  rw [integral_sub_right_eq_self (fun y => phi y * deriv (fun x => (P i).eval x) y ^ 2) (s i),
      integral_sub_right_eq_self (fun y => phi y * ((P i).eval y)^2) (s i)]

#print axioms polynomial_identity
#print axioms polynomial_bound_unshifted
#print axioms polynomial_bound
end AppendixF.Post
