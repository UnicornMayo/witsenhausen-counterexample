import EOddsBuild
import EOddsChi
import EOddsEvaluation
import EScale

/-! All scaled quantities evaluated on the actual truncated state law. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank AppendixD End.Ref
open Intv (Terms Params Hit val Fits)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

structure Local where
  z : ℝ
  d : ℝ
  L : ℝ
  p : ℝ
  q : ℝ
  κ : ℝ
  σ : ℝ

namespace Local
variable (a : Local)
def m := G a.q-G a.p
def K := a.κ/a.m
def ω := k a.z/0.036
def t (x : ℝ) := 0.036*(x-b a.z)
def u₀ := u a.z/a.ω^2
def law := Bayes.group a.p a.q
def moment (j : ℕ) := ∫ x, a.t x^j ∂a.law
def e := -(a.σ*deriv (End.Heat.alpha a.d) a.L)/a.K
def g := -(a.σ*deriv (End.Heat.beta a.d) a.L)/a.K
def f := -(a.σ*(deriv (End.Heat.alpha a.d) a.L+deriv (deriv (End.Heat.alpha a.d)) a.L))/a.K
def h := -(a.σ*(deriv (End.Heat.beta a.d) a.L+deriv (deriv (End.Heat.beta a.d)) a.L))/a.K
def V₀ (x : ℝ) :=
  0.625*(a.K/a.σ)*(2*a.e*v a.z x+3*a.g*((v a.z x)^2-u a.z))^2
def rate := 0.0025*exp (-a.L)*a.σ/a.K
def coeff : Terms :=
  ⟨a.ω,χ a.z a.d a.L,End.Heat.beta a.d a.L, Price.rate a.L,beta a.z,beta (-a.z),
    a.t a.p,a.t a.q,a.u₀,a.e,a.g,a.f,a.h,a.K/a.σ,a.rate,
    a.moment 1,a.moment 2,a.moment 3,a.moment 4,∫ x, a.V₀ x ∂a.law⟩

structure Regular : Prop where
  site : |a.z| ≤ 26
  low : 5.8 ≤ a.d
  high : a.d ≤ 8.26
  fromLeft : a.z-a.p ∈ Icc 1.9 4.81
  fromRight : a.q-a.z ∈ Icc 1.9 4.81
  overlap : 0 < a.κ
  scale : 0 < a.σ

variable {a}
namespace Regular
theorem ordered (h : a.Regular) : a.p < a.q := by linarith only [h.fromLeft.1,h.fromRight.1]
theorem prob (h : a.Regular) : IsProbabilityMeasure a.law := Bayes.group_prob h.ordered
theorem mass (h : a.Regular) : 0 < a.m := sub_pos.mpr (stateLaw.strict h.ordered)
theorem kappa (h : a.Regular) : 0 < a.K := div_pos h.overlap h.mass
theorem omega (h : a.Regular) : 0 < a.ω ∧ a.ω ≤ 1 := by
  have hp : 0 < stiffness a.z := by linarith only [stiffness26 h.site]
  exact ⟨by unfold ω k;positivity,(div_le_one (by norm_num)).mpr (abs_le.mp (k_bound h.site)).2⟩
theorem u_nonneg (_h : a.Regular) : 0 ≤ u a.z :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (m_pos _).le
theorem u_bound (h : a.Regular) : 0 ≤ a.u₀ ∧ a.u₀ ≤ 0.00591 := by
  exact ⟨div_nonneg h.u_nonneg (sq_nonneg _),
    (div_le_iff₀ (sq_pos_of_pos h.omega.1)).mpr (by rw [mul_comm];exact scaled_u h.site)⟩
theorem coeff_u (h : a.Regular) : a.coeff.u = u a.z := by
  change a.ω^2*(u a.z/a.ω^2)=_
  exact mul_div_cancel₀ _ (sq_pos_of_pos h.omega.1).ne'
theorem second (h : a.Regular) : a.moment 2 ≤ 0.01 := by
  unfold moment t
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have hs := (Shape.centered h.site).moment h.fromLeft h.fromRight
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg (0.036:ℝ))).trans (by norm_num [Tilt.M])

end Regular

theorem coeff_v (a : Local) (x : ℝ) : a.coeff.v (a.t x) = v a.z x := by
  change k a.z/0.036*(0.036*(x-b a.z)) = _
  unfold v;ring

theorem t_cont (a : Local) : Continuous a.t := by unfold t;fun_prop

theorem Regular.int (h : a.Regular) {p : ℝ → ℝ} (hp : Continuous p) : Integrable p a.law := by
  let _ : IsProbabilityMeasure (Bayes.group a.p a.q) := h.prob
  exact (Bayes.group_id a.p a.q).int hp

theorem Regular.mom_int (h : a.Regular) (j : ℕ) : Integrable (fun x => a.t x^j) a.law :=
  h.int (a.t_cont.pow _)

theorem mass_integral (h : a.Regular) (p : ℝ → ℝ) :
    (∫ x in a.p..a.q, p x*γ x) = a.m*(∫ x, p x ∂a.law) := by
  have aux (f : ℝ → ℝ) : (∫ x, f x ∂a.law) =
      ((Bayes.source (Icc a.p a.q))⁻¹).toReal * ∫ x in a.p..a.q, f x*γ x := by
    rw [law,Bayes.integral_group,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h.ordered.le]
    simp_rw [AppendixD.Force.gamma_pdf]
    congr 2
    funext x
    exact mul_comm _ _
  have _ := h.prob
  have hc := aux (fun _ => 1)
  simp only [one_mul,integral_const,probReal_univ,one_smul,←G_all] at hc
  rw [aux,←mul_assoc,mul_comm a.m,m,←hc,one_mul]

#print axioms Regular.second
end Local
end AppendixE.Odds.Arc
