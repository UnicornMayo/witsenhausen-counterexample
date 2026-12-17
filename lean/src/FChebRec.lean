import FChebMul
import FTail

/-! The common tail criterion for the absolute coefficient norm of
arbitrary bivariate Chebyshev coefficients. The recursively constructed
sequence evaluates to Appendix E's entire exponential generating function. -/
noncomputable section
namespace AppendixF.Cheb
open AppendixE.Series.Thermal
set_option maxHeartbeats 1000000

theorem recurrence (a b : Coeff) (p : ℕ → Coeff)
    (h : ∀ j : ℕ, ((j:ℝ)+2) • p (j+2) = mul a (p (j+1)) + mul b (p j)) :
    Tail.Rec (fun j => size (p j)) (size a) (size b) := by
  refine ⟨fun j => size_nonneg _, fun j => ?_⟩
  have he := congrArg size (h j)
  rw [size_smul,abs_of_pos (by positivity)] at he
  rw [he]
  exact (size_add _ _).trans (add_le_add (size_mul _ _) (size_mul _ _))

def expansion (a b : Coeff) : ℕ → Coeff
  | 0 => Finsupp.single (0,0) 1
  | 1 => a
  | j+2 => ((j:ℝ)+2)⁻¹ • (mul a (expansion a b (j+1)) + mul b (expansion a b j))

theorem expansion_rec (a b : Coeff) :
    Tail.Rec (fun j => size (expansion a b j)) (size a) (size b) := by
  apply recurrence
  intro j
  rw [expansion,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem eval_expansion (a b : Coeff) (x y : ℝ) (j : ℕ) :
    eval (expansion a b j) x y = P (eval a x y) (eval b x y) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [expansion,P,eval_single]
  | one => rw [expansion,P]
  | more j h₀ h₁ =>
    rw [expansion,eval_smul,eval_add,eval_mul,eval_mul,h₀,h₁,P,div_eq_inv_mul]

theorem expansion_bound (a b : Coeff) (x y : ℝ) (j : ℕ) :
    |P (eval a x y) (eval b x y) j| ≤ size (expansion a b j) := by
  rw [← eval_expansion]
  exact eval_bound _ _ _

theorem expansion_generating (a b : Coeff) (x y : ℝ) (z : ℂ) :
    HasSum (fun j => (eval (expansion a b j) x y : ℂ)*z^j)
      (Complex.exp (eval a x y * z + eval b x y * z^2/2)) := by
  simp only [eval_expansion]
  exact generating _ _ _

#print axioms recurrence
#print axioms expansion_rec
#print axioms expansion_generating
end AppendixF.Cheb
