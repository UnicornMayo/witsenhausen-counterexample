import MBridgeBinaryBWeightBase
import MBridgeBinaryBPairSupport

/-!
The hyperbolic secant kernel ψ(u) = 1/cosh(u/2). Its log curvature is
bounded below by −1/4, and every Gaussian translate integral is finite.
-/
noncomputable section
namespace AppendixB.Sech
open MeasureTheory Real Weight

def psi (x : ℝ) := (cosh (x/2))⁻¹
def first (x : ℝ) := -(sinh (x/2) / cosh (x/2)) / 2
def second (x : ℝ) := -(1/(4*cosh (x/2)^2))

theorem psi_pos (x : ℝ) : 0 < psi x := inv_pos.mpr (cosh_pos _)

theorem psi_even (x : ℝ) : psi (-x) = psi x := by rw [psi,neg_div,cosh_neg,psi]

theorem log_deriv (x : ℝ) : HasDerivAt (fun u => log (psi u)) (first x) x := by
  simp_rw [psi,log_inv]
  refine (((hasDerivAt_id' x).div_const 2).cosh.log (cosh_pos _).ne').neg.congr_deriv ?_
  unfold first
  ring

theorem first_deriv (x : ℝ) : HasDerivAt first (second x) x := by
  have hc := cosh_pos (x/2)
  have h := (hasDerivAt_id' x).div_const 2
  refine (((h.sinh.div h.cosh hc.ne').neg).div_const 2).congr_deriv ?_
  unfold second
  field_simp
  linarith only [cosh_sq_sub_sinh_sq (x/2)]

theorem curvature (x : ℝ) : -(1/4) ≤ second x := by
  exact neg_le_neg (one_div_le_one_div_of_le (by norm_num) (by
    nlinarith [one_le_cosh (x/2)]))

theorem integrand_pos (d L x : ℝ) : 0 < integrand psi d L x :=
  mul_pos (exp_pos _) (psi_pos _)

theorem continuous_integrand (d L : ℝ) : Continuous (integrand psi d L) := by
  unfold integrand psi
  fun_prop (disch:=intro x; exact (cosh_pos _).ne')

theorem integrable {d : ℝ} (hd : 0 < d) (L : ℝ) : Integrable (integrand psi d L) volume := by
  have hi := integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*d^2))
  refine hi.mono_nonneg (continuous_integrand _ _).aestronglyMeasurable
    (.of_forall fun x => (integrand_pos _ _ x).le) (.of_forall fun x => ?_)
  change exp (-x^2/(2*d^2)) * psi (x-L) ≤ exp (-(1/(2*d^2))*x^2)
  rw [show -(1/(2*d^2))*x^2 = -x^2/(2*d^2) by ring]
  exact mul_le_of_le_one_right (exp_pos _).le (inv_le_one_of_one_le₀ (one_le_cosh _))

theorem Z_pos {d : ℝ} (hd : 0 < d) (L : ℝ) : 0 < Z psi d L :=
  Prekopa.mass_pos (continuous_integrand _ _) (integrable hd L) (integrand_pos _ _)

#print axioms first_deriv
#print axioms curvature
#print axioms Z_pos
end AppendixB.Sech
