import ESeriesHeatLaplace
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Euler's beta integral for real parameters summing to one. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

def betaIntegrand (s x : ℝ) := x^(s-1)*(1-x)^(-s)

theorem beta_eval {s : ℝ} (hl : 0 < s) (hu : s < 1) :
    (∫ x in Ioo (0:ℝ) 1, betaIntegrand s x) = π/sin (π*s) := by
  have h₀ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0 < (s:ℂ).re from hl)
    (show 0 < (1-(s:ℂ)).re by simp [hu])
  rw [Complex.Gamma_mul_Gamma_one_sub, show (s:ℂ)+(1-s)=1 by ring,
    Complex.Gamma_one,one_mul,Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at h₀
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_div,Complex.ofReal_sin,Complex.ofReal_mul,h₀]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  dsimp only [betaIntegrand]
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rw [show (1:ℂ)-s-1= -s by ring]

def logistic (t : ℝ) := exp t/(1+exp t)
theorem logistic_neg (t : ℝ) : 1-logistic t=1/(1+exp t) := by
  unfold logistic
  field_simp
  ring

theorem logistic_range : logistic '' univ=Ioo 0 1 := by
  rw [image_univ]
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨by unfold logistic;positivity,
      sub_pos.mp ((logistic_neg t).symm ▸ (by positivity : 0 < 1/(1+exp t)))⟩
  intro hy
  have h := sub_pos.mpr hy.2
  refine ⟨log (y/(1-y)),?_⟩
  rw [logistic,exp_log (div_pos hy.1 h)]
  field_simp
  ring

theorem logistic_mono : MonotoneOn logistic univ := by
  intro x _ y _ h
  rw [logistic,logistic,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [exp_le_exp.mpr h]

theorem logistic_deriv (t : ℝ) :
    HasDerivAt logistic (logistic t*(1-logistic t)) t := by
  refine ((hasDerivAt_exp t).div ((hasDerivAt_exp t).const_add 1)
    (by positivity)).congr_deriv ?_
  unfold logistic
  field_simp

theorem kernel_id (t : ℝ) : Space.K t = exp (t/2)/(1+exp t) := by
  rw [←Space.K_neg,Space.K,neg_neg,←exp_nat_mul]
  norm_num
  ring_nf

theorem beta_point (u t : ℝ) :
    logistic t * (1-logistic t) * betaIntegrand (1/2+u) (logistic t) =
      Space.K t * exp (u*t) := by
  have hx : 0 < logistic t := by unfold logistic;positivity
  have hy : 0 < 1-logistic t := by rw [logistic_neg];positivity
  rw [betaIntegrand,rpow_sub hx,rpow_one,rpow_neg hy.le]
  rw [show ∀ x y z w : ℝ, 0 < x → x*y*(z/x*w⁻¹)=y*(z/w) by
    intro x y z w h;field_simp]
  rw [←div_rpow hx.le hy.le,logistic_neg,
    show logistic t/(1/(1+exp t))=exp t by unfold logistic;field_simp,
    ←exp_mul,kernel_id,show t*(1/2+u)=t/2+u*t by ring,exp_add]
  · ring
  exact hx

theorem K_mgf {u : ℝ} (hl : -(1/2) < u) (hu : u < 1/2) :
    (∫ t, Space.K t * exp (u*t)) = π/cos (π*u) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun t _ => (logistic_deriv t).hasDerivWithinAt) logistic_mono (betaIntegrand (1/2+u))
  simp only [logistic_range,smul_eq_mul,beta_point,setIntegral_univ] at h
  rw [←h,beta_eval (by linarith) (by linarith),show π*(1/2+u)=π*u+π/2 by ring,sin_add_pi_div_two]

#print axioms K_mgf
end AppendixE.Series.Thermal
