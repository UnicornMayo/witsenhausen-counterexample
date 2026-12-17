import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The ordered overlap can be integrated in the posterior probability
of the second group. Its differential gives the ordinary beta integral. -/
noncomputable section
namespace AppendixD.Overlap
open MeasureTheory Real Set
set_option maxHeartbeats 1300000

def density (a z : ℝ) := z^(a-1)*(1-z)^(-a)

theorem beta_value {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    IntegrableOn (density a) (Ioc 0 1) volume ∧
    (∫ z in Ioc 0 1, density a z) = π/sin (π*a) := by
  have h₁ : 0 < (a : ℂ).re := ha
  have h₂ : 0 < (1-(a:ℂ)).re := by simpa using sub_pos.mpr hu
  let F (z : ℝ) : ℂ := (z:ℂ)^((a:ℂ)-1)*(1-(z:ℂ))^(1-(a:ℂ)-1)
  have hf : IntegrableOn F (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent h₁ h₂)
  have hs : EqOn F (fun z => (density a z : ℂ)) (Ioc 0 1) := by
    intro z hz
    dsimp only [F,density]
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hz.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hz.2),Complex.ofReal_sub,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_neg,show 1-(a:ℂ)-1 = -(a:ℂ) by ring]
  constructor
  · have h : Integrable (fun z => (density a z : ℂ)) (volume.restrict (Ioc 0 1)) :=
      hf.congr_fun hs measurableSet_Ioc
    exact h.re
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← setIntegral_congr_fun measurableSet_Ioc hs,
    ← intervalIntegral.integral_of_le zero_le_one]
  change Complex.betaIntegral (a:ℂ) (1-a) = _
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ h₁ h₂,add_sub_cancel,
    Complex.Gamma_one,div_one,Complex.Gamma_mul_Gamma_one_sub,
    Complex.ofReal_div,Complex.ofReal_sin,Complex.ofReal_mul]

theorem beta_change {a : ℝ} (ha : 0 < a) (hu : a < 1)
    {u v : ℝ → ℝ} (h : ∀ y, HasDerivAt u (v y) y)
    (hv : ∀ y, 0 ≤ v y) (hr : ∀ y, u y ∈ Ioo 0 1) :
    Integrable (fun y => v y*density a (u y)) volume ∧
    (∫ y, v y*density a (u y)) ≤ π/sin (π*a) := by
  have hm : Monotone u := monotone_of_deriv_nonneg (fun y => (h y).differentiableAt)
    (fun y => by rw [(h y).deriv]; exact hv y)
  have hd (y : ℝ) (_ : y ∈ (univ : Set ℝ)) := (h y).hasDerivWithinAt (s:=univ)
  have hi : u '' univ ⊆ Ioc (0:ℝ) 1 := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨(hr y).1,(hr y).2.le⟩
  obtain ⟨hf,he⟩ := beta_value ha hu
  constructor
  · have hh := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      MeasurableSet.univ hd (hm.monotoneOn univ) (density a)).mp (hf.mono_set hi)
    simpa only [smul_eq_mul,integrableOn_univ] using hh
  have hh := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd (hm.monotoneOn univ) (density a)
  rw [setIntegral_univ] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh,← he]
  refine setIntegral_mono_set hf ?_ (Filter.Eventually.of_forall fun _ => @hi _)
  refine (ae_restrict_mem measurableSet_Ioc).mono fun z hz => ?_
  exact mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (sub_nonneg.mpr hz.2) _)

theorem split {a p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p^a * q^(1-a) * (q/(p+q)*(1-q/(p+q))) * density a (q/(p+q)) = p*q/(p+q) := by
  let z := q/(p+q)
  have hz : 0 < z := by unfold z; positivity
  have hu : 0 < 1-z := sub_pos.mpr ((div_lt_one (by positivity : 0 < p+q)).mpr (by linarith))
  change p^a*q^(1-a)*(z*(1-z))*density a z = _
  have e₁ : z*z^(a-1) = z^a := by rw [mul_comm,← Real.rpow_add_one hz.ne',sub_add_cancel]
  have e₂ : (1-z)*(1-z)^(-a) = (1-z)^(1-a) := by
    rw [mul_comm,← Real.rpow_add_one hu.ne',show -a+1=1-a by ring]
  have e₃ : q*(1-z) = p*z := by unfold z; field_simp; ring
  calc
    _ = p^a*(z*z^(a-1))*(q^(1-a)*((1-z)*(1-z)^(-a))) := by unfold density; ring
    _ = _ := by
      rw [e₁,e₂,← mul_rpow hp.le hz.le,← mul_rpow hq.le hu.le,e₃,
        ← Real.rpow_add (mul_pos hp hz),add_sub_cancel,Real.rpow_one]
      unfold z
      ring
#print axioms beta_change
end AppendixD.Overlap
