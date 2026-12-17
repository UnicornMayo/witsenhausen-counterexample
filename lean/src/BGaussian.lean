import BBase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian products in site coordinates. The means move proportionally
to the signed spacing, and the precisions are fixed. -/
noncomputable section
namespace AppendixB.Trial
open Real MeasureTheory Set
set_option maxHeartbeats 1600000

structure Evaluates (f : ℝ → ℝ) (m : ℝ) : Prop where
  integ : Integrable f volume
  value : (∫ y, f y) = m

namespace Evaluates

variable {f g : ℝ → ℝ} {m n : ℝ}
theorem add (hf : Evaluates f m) (hg : Evaluates g n) :
    Evaluates (fun y => f y + g y) (m+n) :=
  ⟨hf.integ.add hg.integ, by rw [integral_add hf.integ hg.integ,hf.value,hg.value]⟩

theorem scale (hf : Evaluates f m) (a : ℝ) :
    Evaluates (fun y => a*f y) (a*m) :=
  ⟨hf.integ.const_mul _, by rw [integral_const_mul,hf.value]⟩

theorem congr (hf : Evaluates f m) (hg : ∀ y, g y = f y) : Evaluates g m :=
  (funext hg).symm ▸ hf
end Evaluates

def atom (q u d y : ℝ) := exp (-(q/2)*(y-u*d)^2) / √(2*π)
def boost (k z b d y : ℝ) := √(2*π)*exp (b+(k/2)*(y-z*d)^2)
def rate (q u r v k z : ℝ) :=
  ((q*u+r*v-k*z)^2/(q+r-k) - q*u^2 - r*v^2 + k*z^2)/2
def entry (q u r v k z b α x : ℝ) :=
  exp (b+(rate q u r v k z-α)*x)/√(q+r-k)

theorem atom_eval {q : ℝ} (hq : 0 < q) (u d : ℝ) :
    Evaluates (atom q u d) (1/√q) := by
  have hi : Integrable (fun y : ℝ => exp (-(q/2)*y^2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  constructor
  · exact (hi.comp_sub_right (u*d)).div_const (√(2*π))
  · unfold atom
    rw [integral_div, integral_sub_right_eq_self (fun y : ℝ => exp (-(q/2)*y^2)),
      integral_gaussian, show π/(q/2) = 2*π/q by ring, sqrt_div (by positivity)]
    have hp : 0 < √(2*π) := by positivity
    field_simp

theorem entry_eval {q r k : ℝ} (h : 0 < q+r-k) (u v z b d : ℝ) :
    Evaluates (fun y => atom q u d y * atom r v d y * boost k z b d y)
      (entry q u r v k z b 0 (d^2)) := by
  unfold entry
  rw [sub_zero,div_eq_mul_one_div]
  refine ((atom_eval h ((q*u+r*v-k*z)/(q+r-k)) d).scale _).congr ?_
  intro y
  unfold atom boost
  have hp : 0 < √(2*π) := by positivity
  field_simp
  simp only [← exp_add]
  congr 1
  unfold rate
  field_simp
  ring

theorem entry_scale (q u r v k z b α x : ℝ) :
    entry q u r v k z b α x = exp (-(α*x))*entry q u r v k z b 0 x := by
  unfold entry
  rw [← mul_div_assoc,← exp_add]
  congr 2
  ring

theorem entry_convex (q u r v k z b α : ℝ) :
    ConvexOn ℝ univ (entry q u r v k z b α) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a c ha hc ht
  simp only [smul_eq_mul,entry]
  have h := convexOn_exp.2 (mem_univ (b+(rate q u r v k z-α)*x))
    (mem_univ (b+(rate q u r v k z-α)*y)) ha hc ht
  simp only [smul_eq_mul] at h
  rw [show b+(rate q u r v k z-α)*(a*x+c*y) =
    a*(b+(rate q u r v k z-α)*x) + c*(b+(rate q u r v k z-α)*y) by
      linarith only [congrArg (fun t => t*b) ht]]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (sqrt_nonneg _)

#print axioms entry_eval
#print axioms entry_convex
end AppendixB.Trial
