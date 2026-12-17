import ATransfer
import ASubstitutionLoss
/-! An integral check of the published central correction and the bound
on the truncated excess. The whole-line proof is also available. -/
noncomputable section
namespace AppendixA
open Real Set MeasureTheory Center Substitution
set_option maxHeartbeats 1400000
variable {t : ℝ}

theorem correction_three (ht : 0 < t) (hu : t ≤ 0.46) :
    (∫ y in Icc (-√3) (√3), (phi y / M t y)*(1-y^2)) ≤ 0 := by
  have h : Continuous (fun x : ℝ => 1-x^2) := by fun_prop
  have e (x : ℝ) : HasDerivAt (fun u => u-u^3/3) (1-x^2) x := by
    have v := hasDerivAt_id' x
    exact (v.sub ((v.pow 3).div_const 3)).congr_deriv (by norm_num)
  have h0 : (∫ y in Icc (-√3) (√3), 1-y^2) = (0:ℝ) := by
    rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (neg_le_self (sqrt_nonneg _)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x) (h.intervalIntegrable _ _)]
    linarith only [congrArg (fun y => y * √3) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have hm : Continuous (fun y => (phi y / M t y)*(1-y^2)) := by
    have hd (x : ℝ) := (Pair.M_pos ht x).ne'
    have hc : Continuous (M t) := by unfold M; fun_prop
    have hp : Continuous phi := by unfold phi; fun_prop
    exact (hp.div hc hd).mul h
  have hh : (∫ y in Icc (-√3) (√3), (phi 1 / M t 1)*(1-y^2)) = 0 := by
    rw [integral_const_mul,h0,mul_zero]
  refine le_trans ?_ hh.le
  apply setIntegral_mono_on hm.integrableOn_Icc (h.integrableOn_Icc.const_mul _) measurableSet_Icc
  intro y hy
  have hs := abs_le.mpr (show -√3 ≤ y ∧ y ≤ √3 from hy)
  have hz := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,sq_sqrt (by norm_num)] at hz
  rcases le_total (y^2) (1^2) with he|he
  · exact mul_le_mul_of_nonneg_right (ratio_mono ht hu he (by norm_num)) (by linarith)
  · exact mul_le_mul_of_nonpos_right (ratio_mono ht hu he (by linarith)) (by linarith)

theorem integral_excess (ht : 0 < t) (hu : t ≤ 0.46) {S : Set ℝ} :
    (∫ y in S, paid t y) ≤ 1.068*coeff t*(∫ y, mass t y) := by
  have hi := (weighted_mass ht hu).1
  have hf := free_integrable ht hu
  obtain ⟨hi',hl⟩ := loss_control ht hu hi hf
  have he : paid t = (fun y => (U t y)^2 / denom mask (coeff t) t y * phi y) -
      (fun y => (U t y)^2 / baseD t y * phi y) := by
    funext y
    simp only [paid,excess,Pi.sub_apply,sub_mul]
  have hp : Integrable (paid t) volume := he.symm ▸ hi'.sub hf
  apply le_trans (setIntegral_le_integral hp (Filter.Eventually.of_forall (paid_nonneg ht hu)))
  rw [he,Pi.sub_def,integral_sub hi' hf]
  have hm : 0 ≤ ∫ y, mass t y := by
    apply integral_nonneg
    intro y
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by unfold phi; positivity)) (Pair.M_pos ht y).le
  unfold loss free at hl
  linarith only [hl,mul_nonneg (coeff_pos t ht hu).le hm]

theorem truncated_excess (ht : 0 < t) (hu : t ≤ 0.46) :
    (∫ y in {y : ℝ | |y| ≤ √18}, paid t y) ≤
    2.136*t*coeff t*exp (-5/2)/√π * (√(r t) * LogIntegral.I (r t-K t)) := by
  refine (integral_excess ht hu).trans ?_
  rw [mass_eq ht]
  have hb := coeff_pos t ht hu
  have ha : 0 ≤ r t-K t := by linarith only [gap ht]
  have hg := (LogIntegral.gaussian ha (r_lower ht hu)).2
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1.068*coeff t)).trans ?_
  rw [show exp (-r t) = t*exp (-5/2) by
    rw [show -r t = log t+ -5/2 by unfold r; ring,exp_add,exp_log ht]]
  exact le_of_eq (by ring)

#print axioms correction_three
#print axioms truncated_excess
end AppendixA
