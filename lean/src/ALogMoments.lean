import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact moments for the two trial polynomials, in the coordinate t = −log u. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set
set_option maxHeartbeats 2000000

def X (t : ℝ) := exp (-t/2)
def w (a : ℝ) := 1+a/4
def d (a : ℝ) := 7*a/8
def D (a : ℝ) := 16+12*a
def mp (a : ℝ) := d a+0.8
def mn (a : ℝ) := a/4+0.8
def Cp (a t : ℝ) := d a+w a*X t^4+t
def Cn (a t : ℝ) := w a+(d a-t)*X t^4
def Pp (t : ℝ) := 2+17*X t
def Pn (t : ℝ) := 23-8*X t

def major (a m C P t : ℝ) := X t^2*(D a^2+(C-m)*P*(C*P-2*D a))

def Eval (f : ℝ → ℝ) (v : ℝ) := IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = v

theorem Eval.add {f g : ℝ → ℝ} {v u : ℝ} (hf : Eval f v) (hg : Eval g u) :
    Eval (fun t => f t+g t) (v+u) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem monomial (k j : ℕ) (hk : 0 < k) (c : ℝ) :
    Eval (fun t => c*t^j*X t^k) (c*((1/((k:ℝ)/2))^(j+1)*j.factorial)) := by
  have hp : 0 < (k:ℝ)/2 := by positivity
  have he := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (j:ℝ)+1 by positivity) hp
  rw [Gamma_nat_eq_factorial,add_sub_cancel_right,
    show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by norm_cast,Real.rpow_natCast] at he
  simp_rw [Real.rpow_natCast] at he
  have hx (t : ℝ) : exp (-(k/2*t)) = X t^k := by
    rw [X,← exp_nat_mul]; congr 1; ring
  simp_rw [hx] at he
  have hi : IntegrableOn (fun t : ℝ => t^j*X t^k) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at he
    exact (by positivity : 0 < (1/((k:ℝ)/2))^(j+1)*(j.factorial:ℝ)).ne he
  simp_rw [mul_assoc]
  exact ⟨hi.const_mul _, by rw [integral_const_mul,he]⟩

#print axioms monomial
end AppendixA.LogIntegral
