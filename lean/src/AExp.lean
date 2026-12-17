import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Fourth derivative comparison of Appendix A. There is no compact interval assumption. -/
open Real Set
namespace Exponential
noncomputable section

theorem second {f g j : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (j x) x) (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (s : ∀ x, 0 ≤ j x) (x : ℝ) : 0 ≤ f x := by
  have mg : Monotone g := monotone_of_deriv_nonneg
    (fun y => (dg y).differentiableAt) (fun y => by rw [(dg y).deriv]; exact s y)
  rcases le_total 0 x with hp|hn
  · have m : MonotoneOn f (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y _ => (df y).continuousAt.continuousWithinAt
      · exact fun y _ => (df y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(df y).deriv,← g₀]
        exact mg (interior_subset hy).1
    simpa only [f₀] using m (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp) hp
  · have m : AntitoneOn f (Icc x 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun y _ => (df y).continuousAt.continuousWithinAt
      · exact fun y _ => (df y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(df y).deriv,← g₀]
        exact mg (interior_subset hy).2
    simpa only [f₀] using m (left_mem_Icc.mpr hn) (right_mem_Icc.mpr hn) hn

def J (a b c d p q r s x : ℝ) :=
  (a*x^2+b*x+c)*exp x+d*exp (-x)+(p*x^3+q*x^2+r*x+s)

theorem derivative (a b c d p q r s x : ℝ) :
    HasDerivAt (J a b c d p q r s)
      (J a (2*a+b) (b+c) (-d) 0 (3*p) (2*q) r x) x := by
  have v := hasDerivAt_id' x
  have e := ((((((v.pow 2).const_mul a).add (v.const_mul b)).add_const c).mul v.exp).add
              (v.neg.exp.const_mul d)).add
              (((((v.pow 3).const_mul p).add ((v.pow 2).const_mul q)).add (v.const_mul r)).add_const s)
  exact e.congr_deriv (by simp only [J,Pi.neg_apply,Pi.pow_apply,Pi.add_apply]; ring)

/-- Taylor comparison with the cubic interpolant at zero. -/
theorem fourth (a b c d : ℝ)
    (pos : ∀ x : ℝ, 0 ≤ exp x*(a*x^2+(b+8*a)*x+c+4*b+12*a)+d*exp (-x)) (x : ℝ) :
    0 ≤ J a b c d (-(6*a+3*b+c-d)/6) (-(2*a+2*b+c+d)/2) (d-c-b) (-c-d) x := by
  apply second (derivative _ _ _ _ _ _ _ _) (derivative _ _ _ _ _ _ _ _) _ _ _ x
  · simp only [J,neg_zero,exp_zero]; ring
  · simp only [J,neg_zero,exp_zero]; ring
  · intro y
    apply second (derivative _ _ _ _ _ _ _ _) (derivative _ _ _ _ _ _ _ _) _ _ _ y
    · simp only [J,neg_zero,exp_zero]; ring
    · simp only [J,neg_zero,exp_zero]; ring
    · intro z
      unfold J
      linarith only [pos z]

def Δ (x : ℝ) := exp x-1-x

theorem lower (v : ℝ) :
    v^2 ≤ 2*Δ v*(1-v/3+v^2/30) := by
  have a := fourth (1/15) (-2/3) 2 0 (by
    intro x
    linarith only [mul_nonneg (exp_pos x).le (sq_nonneg (x-1)), exp_pos x]) v
  unfold J at a
  unfold Δ
  linarith only [a]

end
end Exponential
