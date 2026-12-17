import DBranch
import Mathlib.Probability.Moments.MGFAnalytic

/-! Real analyticity of the Gaussian risk from finite risk at each action.
The nonnegative convolution is an exponential factor times the moment
generating function of a positive measure. Two squared errors, with fixed
reference values zero and one, recover the action-dependent loss. -/
noncomputable section
namespace AppendixD
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1500000

theorem analytic_gaussian {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hi : ∀ s, Integrable (fun y => f y * phi (y-s)) volume) (t : ℝ) :
    AnalyticAt ℝ (fun s => ∫ y, f y * phi (y-s)) t := by
  let w := fun y => ENNReal.ofReal (f y * phi y)
  have hw : Measurable w := by unfold w phi; fun_prop
  have ht : ∀ᵐ y ∂volume, w y < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have scale (s y : ℝ) :
      (w y).toReal • exp (s * y) = exp ((1/2)*s^2) * (f y * phi (y-s)) := by
    rw [smul_eq_mul,show (w y).toReal = f y * phi y from
      ENNReal.toReal_ofReal (mul_nonneg (hp y) (phi_pos _).le)]
    unfold phi
    rw [mul_assoc,div_mul_eq_mul_div,← exp_add,
      ← mul_assoc, mul_comm _ (f y),mul_assoc,← mul_div_assoc (exp _),← exp_add]
    ring_nf
  have hall : integrableExpSet id (volume.withDensity w) = univ := by
    apply eq_univ_of_forall
    intro s
    change Integrable (fun y => exp (s*id y)) (volume.withDensity w)
    rw [integrable_withDensity_iff_integrable_smul' hw ht]
    simp only [id_eq,scale]
    exact (hi s).const_mul _
  have ha : AnalyticAt ℝ (mgf id (volume.withDensity w)) t :=
    analyticAt_mgf (by rw [hall,interior_univ]; exact mem_univ _)
  have hid : AnalyticAt ℝ (@id ℝ) t := analyticAt_id
  have he := ((analyticAt_const (v:=(-1/2:ℝ))).mul (hid.pow 2)).rexp
  have h : (fun s => ∫ y, f y * phi (y-s)) =
      (exp ∘ ((fun _ : ℝ => (-1/2:ℝ)) * (@id ℝ)^2)) * mgf id (volume.withDensity w) := by
    funext s
    simp only [Pi.mul_apply,Function.comp_apply,Pi.pow_apply,id_eq,mgf]
    rw [integral_withDensity_eq_integral_toReal_smul hw ht]
    simp only [scale]
    rw [integral_const_mul,←mul_assoc,←exp_add,show -1/2*s^2+1/2*s^2 = 0 by ring,
      exp_zero,one_mul]
  rw [h]
  exact he.mul ha

theorem analytic_of_int_risk {g : ℝ → ℝ} (hg : Measurable g)
    (hi : ∀ s, Integrable (riskAt g s) volume) : analyticRisk g := by
  let h := fun (a y : ℝ) => (g y-a)^2
  have ih (a s : ℝ) : Integrable (fun y => h a y * phi (y-s)) volume := by
    apply (((hi s).comp_sub_right s).const_mul 2 |>.add
      ((Tail.int_phi.comp_sub_right s).const_mul (2*(s-a)^2))).mono_nonneg
    · unfold h phi
      fun_prop
    · exact ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (phi_pos _).le
    refine ae_of_all _ fun y => ?_
    change (g y-a)^2 * phi (y-s) ≤ 2*riskAt g s (y-s)+2*(s-a)^2*phi (y-s)
    rw [riskAt,Param.shift]
    linarith only [mul_nonneg (sq_nonneg (g y-2*s+a)) (phi_pos (y-s)).le]
  let F := fun (a s : ℝ) => ∫ y, h a y * phi (y-s)
  have he : risk g = fun s => (1-s)*F 0 s + s * F 1 s + (s^2-s) := by
    funext s
    calc
      risk g s = ∫ y, (1-s)*(h 0 y * phi (y-s)) + s*(h 1 y * phi (y-s)) +
          (s^2-s)*phi (y-s) := by
        rw [risk,← integral_sub_right_eq_self (riskAt g s) s]
        congr 1
        funext y
        rw [riskAt,Param.shift]
        unfold h
        ring
      _ = _ := by
        have h₁ := (ih 0 s).const_mul (1-s)
        have h₂ := (ih 1 s).const_mul s
        have h₃ : Integrable (fun y => (1-s)*(h 0 y * phi (y-s)) + s*(h 1 y * phi (y-s))) volume :=
          h₁.add h₂
        rw [integral_add h₃ ((Tail.int_phi.comp_sub_right s).const_mul (s^2-s)),
          integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,
          integral_sub_right_eq_self phi,phi_integral,mul_one]
  intro t
  have ha (a : ℝ) : AnalyticAt ℝ (F a) t :=
    analytic_gaussian (f:=h a) (by unfold h; fun_prop) (fun _ => sq_nonneg _) (ih a) t
  have hid : AnalyticAt ℝ (@id ℝ) t := analyticAt_id
  rw [he]
  exact ((((analyticAt_const (v:=1)).sub hid).mul (ha 0)).add (hid.mul (ha 1))).add
    ((hid.pow 2).sub hid)

theorem analytic_of_estimator {g : ℝ → ℝ} (hg : Estimator g) : analyticRisk g :=
  analytic_of_int_risk hg.measurable hg.int_risk

#print axioms analytic_of_int_risk
#print axioms analytic_of_estimator
end AppendixD
