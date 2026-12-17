import EOddsGroup
import EOddsJet
import EOddsFixed

/-! Pointwise and averaged identities for the two log-ratio
derivatives of the active charge, using the exact conditional law. -/
noncomputable section
namespace AppendixE.Odds.Arc.Local
open Real MeasureTheory Set AppendixD End.Ref Rank
open Intv (Terms Params Hit val Fits)
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500

variable (a : Local)
def H₁ (x : ℝ) := a.coeff.pointH a.e a.g (a.t x)-a.rate*(v a.z x)^4
def H₂ (x : ℝ) := a.coeff.pointH a.f a.h (a.t x)+2*a.V₀ x
def bar₁ := a.coeff.mean a.e a.g-a.rate*(a.ω^4*a.moment 4)
def bar₂ := a.coeff.mean a.f a.h+2*a.coeff.V

theorem h₁_cont : Continuous a.H₁ := by
  have := v_cont a.z
  have := a.t_cont
  unfold H₁ Terms.pointH Terms.v;fun_prop

theorem h₂_cont : Continuous a.H₂ := by
  have := v_cont a.z
  have := a.t_cont
  unfold H₂ Terms.pointH Terms.v V₀;fun_prop

variable {a}
theorem Regular.slope (h : a.Regular) (x : ℝ) :
    a.coeff.slope (a.t x) =
    activeSlope (χ a.z a.d a.L) (End.Heat.beta a.d a.L) (Price.rate a.L) (u a.z) (v a.z x) := by
  unfold Terms.slope; rw [h.coeff_u,a.coeff_v];rfl

theorem Regular.reference (h : a.Regular) (x B : ℝ) :
    a.coeff.reference (a.t x) B = nomSlope B (u a.z) (v a.z x) := by
  unfold Terms.reference; rw [h.coeff_u,a.coeff_v];rfl

theorem Regular.jet₁ (h : a.Regular) (x : ℝ) :
    (-a.σ/a.K)*Arc.jet₁ a.z a.d a.L (v a.z x) = a.H₁ x := by
  unfold H₁ Terms.pointH
  rw [h.coeff_u,a.coeff_v]
  simp only [Arc.jet₁,tangent,pulse,coeff,e,g,rate];ring

theorem Regular.jet₂ (h : a.Regular) (x : ℝ) :
    (-a.σ/a.K)*Arc.jet₂ a.z a.d a.L (v a.z x) = a.H₂ x := by
  have hk := h.kappa
  have hs := h.scale
  unfold H₂ Terms.pointH
  rw [h.coeff_u,a.coeff_v]
  simp only [Arc.jet₂,tangent,pulse,coeff,V₀,e,g,f,Local.h]
  field_simp;ring

theorem Regular.qMean (h : a.Regular) :
    (∫ x, (a.t x^2-a.u₀)^2 ∂a.law) = a.coeff.Q₂ := by
  let _ := h.prob
  simp_rw [show ∀ x, (a.t x^2-a.u₀)^2=a.t x^4-(2*a.u₀)*a.t x^2+a.u₀^2 by intro;ring]
  have hh : Integrable (fun x => a.t x^4-2*a.u₀*a.t x^2) a.law := (h.mom_int 4).sub ((h.mom_int 2).const_mul _)
  rw [integral_add hh (integrable_const _),
    integral_sub (h.mom_int 4) ((h.mom_int 2).const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  rfl

theorem Regular.hMean (h : a.Regular) (r s : ℝ) :
    (∫ x, a.coeff.pointH r s (a.t x) ∂a.law) = a.coeff.mean r s := by
  let b := a.coeff
  let A := b.X*r
  let B := b.T r s
  let C := (b.T r s+2*(a.ω^3*s))*a.u₀
  let D := 11.25*(a.ω^4*b.β)*s
  let Q := fun x => (a.t x^2-a.u₀)^2
  have he (x) : a.coeff.pointH r s (a.t x) =
      A*a.t x^2+B*a.t x^3-C*a.t x^1-D*Q x := by
    rw [a.coeff.point_eq]
    unfold A B C D Q b
    simp only [coeff];ring
  have hA : Integrable (fun x => A*a.t x^2) a.law := (h.mom_int 2).const_mul A
  have hB : Integrable (fun x => B*a.t x^3) a.law := (h.mom_int 3).const_mul B
  have hC : Integrable (fun x => C*a.t x^1) a.law := (h.mom_int 1).const_mul C
  have hD : Integrable (fun x => D*Q x) a.law := h.int (by have := a.t_cont;unfold Q;fun_prop)
  simp_rw [he]
  have hAB : Integrable (fun x => A*a.t x^2+B*a.t x^3) a.law := hA.add hB
  have hAC : Integrable (fun x => A*a.t x^2+B*a.t x^3-C*a.t x^1) a.law := hAB.sub hC
  rw [integral_sub hAC hD,integral_sub hAB hC, integral_add hA hB,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul]
  unfold Q;rw [h.qMean];rfl

theorem Regular.H₁ (h : a.Regular) : (∫ x, a.H₁ x ∂a.law) = a.bar₁ := by
  have ht (x) : a.rate*v a.z x^4 = a.rate*(a.ω^4*a.t x^4) := by
    rw [←a.coeff_v,Terms.v,mul_pow];rfl
  unfold Local.H₁
  rw [integral_sub (h.int (by have := a.t_cont;unfold Terms.pointH Terms.v;fun_prop))
    (h.int (by have := v_cont a.z;fun_prop)),h.hMean]
  simp_rw [ht,integral_const_mul];rfl

theorem Regular.H₂ (h : a.Regular) : (∫ x, a.H₂ x ∂a.law) = a.bar₂ := by
  unfold Local.H₂
  rw [integral_add (h.int (by have := a.t_cont;unfold Terms.pointH Terms.v;fun_prop))
    (h.int (by have := v_cont a.z;unfold V₀;fun_prop)),h.hMean,integral_const_mul]
  rfl

#print axioms Regular.jet₂
#print axioms Regular.H₁
#print axioms Regular.H₂
end AppendixE.Odds.Arc.Local
