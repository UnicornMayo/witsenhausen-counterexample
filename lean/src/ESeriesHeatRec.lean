import ESeriesFourier
import Mathlib.Analysis.Complex.TaylorSeries

/-! The powers used in the heat expansion can be formed by a
two-term recurrence at the real parameter values. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

def P (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n+2 => (a*P a b (n+1)+b*P a b n)/(n+2:ℝ)

def A (a b : ℝ) (z : ℂ) := Complex.exp (a*z+b*z^2/2)

variable (a b : ℝ)

theorem dA (z : ℂ) : HasDerivAt (A a b) ((a+b*z)*A a b z) z := by
  have h := hasDerivAt_id' z
  refine (((h.const_mul (a:ℂ)).add (((h.pow 2).const_mul (b:ℂ)).div_const 2)).cexp).congr_deriv ?_
  unfold A
  norm_num
  ring

theorem dI (n : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv n (A a b)) (iteratedDeriv (n+1) (A a b) z) z := by
  rw [iteratedDeriv_succ]
  have h : ContDiff ℂ (n+1) (A a b) := by unfold A;fun_prop
  exact (h.differentiable_iteratedDeriv' n z).hasDerivAt

theorem drec (n : ℕ) (z : ℂ) :
    iteratedDeriv (n+2) (A a b) z =
      (a+b*z)*iteratedDeriv (n+1) (A a b) z+((n:ℂ)+1)*b*iteratedDeriv n (A a b) z := by
  have h (z : ℂ) := ((hasDerivAt_id' z).const_mul (b:ℂ)).const_add (a:ℂ)
  induction n generalizing z with
  | zero =>
    have h₁ : iteratedDeriv 1 (A a b) = fun z => (a+b*z)*A a b z :=
      funext fun t => by rw [iteratedDeriv_one];exact (dA a b t).deriv
    have hd := dI a b 1 z
    rw [h₁] at hd
    have he := hd.unique ((h z).mul (dA a b z))
    rw [he,h₁,iteratedDeriv_zero]
    push_cast
    ring
  | succ n ih =>
    have hd := dI a b (n+2) z
    rw [funext ih] at hd
    have he := hd.unique (((h z).mul (dI a b (n+1) z)).add ((dI a b n z).const_mul ((n+1:ℂ)*b)))
    rw [he]
    push_cast
    ring

theorem dval (n : ℕ) :
    iteratedDeriv n (A a b) 0 = (n.factorial:ℂ)*P a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A,P]
  | one => rw [iteratedDeriv_one,(dA a b 0).deriv];simp [A,P]
  | more n h₀ h₁ =>
    rw [drec,h₀,h₁,P,Nat.factorial_succ (n+1),Nat.factorial_succ n]
    push_cast
    have hn : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2≠0 by omega)
    field_simp
    ring

theorem generating (z : ℂ) : HasSum (fun n => (P a b n:ℂ)*z^n) (A a b z) := by
  have h : Differentiable ℂ (A a b) := fun t => (dA a b t).differentiableAt
  apply (Complex.hasSum_taylorSeries_of_entire h 0 z).congr_fun
  intro n
  rw [dval,sub_zero,smul_eq_mul,smul_eq_mul]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

#print axioms generating
end AppendixE.Series.Thermal
