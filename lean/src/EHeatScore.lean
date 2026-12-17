import EHeatBarriers

/-! Analytic lower tangent and cubic estimates for the logistic score. -/
noncomputable section
namespace AppendixE.Barrier
open Real AppendixA End.Heat
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500
variable {x a d A B C : ℝ} {P : ℝ → ℝ → ℝ}

theorem tangent (hx : x ≤ 0) : 1/2+x/4 ≤ exp x/(1+exp x) := by
  let f (t : ℝ) := (2-t)*exp t-2-t
  have hv (t : ℝ) : HasDerivAt f ((1-t)*exp t-1) t := by
    refine (((((hasDerivAt_id' t).const_sub 2).mul (hasDerivAt_exp t)).sub_const 2).sub
      (hasDerivAt_id' t)).congr_deriv ?_
    ring
  have hf : Antitone f := antitone_of_hasDerivAt_nonpos hv fun t => by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [←exp_add,neg_add_cancel,exp_zero] at h
    change (1-t)*exp t - 1 ≤ 0
    linarith
  have hh := hf hx
  rw [le_div_iff₀ (by positivity)]
  unfold f at hh
  rw [exp_zero] at hh
  linarith only [hh]

theorem monotone (h : x ≤ a) : exp x/(1+exp x) ≤ exp a/(1+exp a) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [exp_le_exp.mpr h]

theorem top (hd : 5.8 ≤ d) (hu : d ≤ 8.26) (hx : x < 0.45)
    (ha : d*(x-0.45) ≤ a) : 2.9+12*(x-0.45) ≤ d*exp a/(1+exp a) := by
  have hh := monotone ((mul_le_mul_of_nonpos_right hu (by linarith : x-0.45 ≤ 0)).trans ha)
  have ht := (tangent (show 8.26*(x-0.45) ≤ 0 by linarith)).trans hh
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ exp a/(1+exp a)))
  linarith only [ht,hx]

theorem score (h₁ : Early P A B C) (h₂ : Late P A B C)
    (hd : 5.8 ≤ d) (hu : d ≤ 8.26) (hx : 0 ≤ x) (ha : d*(x-0.45) ≤ a)
    (hq : 0 ≤ Q A B C x) :
    Q' A B C x - (d*exp a/(1+exp a) + x-2.65)*Q A B C x ≤ P d x := by
  rcases lt_or_ge x 0.45 with ht|ht
  · have hc := h₁ d (20*x) hd hu (by positivity) (by linarith)
    rw [early,show 20*x/20=x by ring,residual] at hc
    linarith only [hc,mul_le_mul_of_nonneg_right (top hd hu ht ha) hq]
  have hv := sub_nonneg.mpr ht
  have hj : 0 ≤ j (x-0.45) := by unfold j u;positivity
  have hj' : j (x-0.45) ≤ exp a :=
    (exp_three _).trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hd hv).trans ha))
  have hk : d*j (x-0.45)/(1+j (x-0.45)) ≤ d*exp a/(1+exp a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hj' (show 0 ≤ d by linarith)]
  have hc := h₂ d (x-0.45) hd hu hv
  rw [late,sub_add_cancel,residual] at hc
  have hh : Q' A B C x - (x-2.65)*Q A B C x-P d x ≤
      d*j (x-0.45)*Q A B C x/(1+j (x-0.45)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hc])
  rw [mul_div_right_comm] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hk hq]

#print axioms score
end AppendixE.Barrier
