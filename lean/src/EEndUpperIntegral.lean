import EEndPair

/-! A paired upper bound gives an exact integral estimate, including
the case of a negative constant term. -/
noncomputable section
namespace AppendixE.End.Heat.Upper
open MeasureTheory Real Filter Topology Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def V (a c d t : ℝ) := (2/a)*(c*arctan (exp (a*t))-
  d*(t^2+2*t/a+2/a^2)*exp (-(a*t)))

theorem deriv_V {a : ℝ} (ha : 0 < a) (c d t : ℝ) :
    HasDerivAt (V a c d) (2*c*K (a*t)+2*d*t^2*exp (-(a*t))) t := by
  have h := hasDerivAt_id' t
  have h₁ := ((hasDerivAt_arctan _).comp t (h.const_mul a).exp).const_mul c
  have h₂ := (((h.pow 2).add ((h.const_mul 2).div_const a)).add_const (2/a^2)).const_mul d
  have h₃ := (h.const_mul a).neg.exp
  refine ((h₁.sub (h₂.mul h₃)).const_mul (2/a)).congr_deriv ?_
  simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply]
  unfold K
  field_simp
  ring

variable {a L s x c d : ℝ}

theorem shift (ha : 2*a*(-s)=L) (hx : x=a-s) (t : ℝ) :
    w (2*a) L (x+t) = phi 0*exp (-x^2/2)*rho s t*K (a*t) := by
  have he := representation ha t
  rw [show 2*a/2+-s=x by linarith,show 2*a*t/2=a*t by ring] at he
  rw [he,rho,mul_assoc (phi 0) _ _,mul_assoc (phi 0) _ _,←exp_add,←exp_add,mul_assoc (phi 0) _ _,←exp_add]
  have hh : -(2*a)^2/8-L/2+-(-s+t)^2/2 = -x^2/2+(-t^2/2+s*t) := by
    rw [hx,←ha]
    ring
  rw [hh,mul_assoc]

theorem integrated {p : ℝ → ℝ} (ha : 0 < a) (hr : 2*a*(-s)=L) (hx : x=a-s)
    (hi : Integrable (fun y => p y*w (2*a) L y) volume)
    (hd : 0 ≤ d) (hs : ∀ t, 0 ≤ t → cond s t (fun r => p (x+r)) ≤ 2*c+2*d*t^2) :
    2*a*(∫ y, p y*w (2*a) L y) ≤ phi 0*exp (-x^2/2)*(π*c+8*d/a^2) := by
  let k := phi 0*exp (-x^2/2)
  have hk : 0 < k := mul_pos (phi_pos _) (exp_pos _)
  let f (t : ℝ) := p (x+t)*w (2*a) L (x+t)
  have hj : Integrable f volume := hi.comp_add_left x
  have hj' : Integrable (fun t => f t+f (-t)) volume := hj.add hj.comp_neg
  let F (t : ℝ) := k*((2/a)*(c*arctan (exp (a*t)))-V a c d 0)
  have he (b : ℝ) (hb : 0 ≤ b) :
      (∫ t in (0:ℝ)..b, f t+f (-t)) ≤ F b := by
    have dv (t : ℝ) := (deriv_V ha c d t).const_mul k
    apply le_trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb
      (fun t _ => (dv t).continuousAt.continuousWithinAt)
      (fun t _ => (dv t).hasDerivWithinAt) hj'.integrableOn ?_) ?_
    · intro t ht
      have hh : 0 ≤ K (a*t) := by unfold K;positivity
      have hu : K (a*t) ≤ exp (-(a*t)) := by
        rw [K,exp_neg,div_le_iff₀ (by positivity)]
        field_simp
        linarith
      have h₁ := mul_le_mul_of_nonneg_right (hs t ht.1.le) hh
      have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*d*t^2 by positivity)
      have h₃ : cond s t (fun r => p (x+r))*K (a*t) ≤
          2*c*K (a*t)+2*d*t^2*exp (-(a*t)) := by linarith only [h₁,h₂]
      unfold f
      rw [shift hr hx,shift hr hx,mul_neg,K_even]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ hk.le)
      unfold k cond
      ring
    unfold F
    rw [mul_sub]
    apply sub_le_sub _ le_rfl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self _
      (by positivity : 0 ≤ d*(b^2+2*b/a+2/a^2)*exp (-(a*b)))) (by positivity)) hk.le
  have h₁ : Tendsto (fun t : ℝ => arctan (exp (a*t))) atTop (𝓝 (π/2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))
  have h₂ : Tendsto F atTop (𝓝 (k*((2/a)*(c*(π/2))-V a c d 0))) :=
    (((h₁.const_mul _).const_mul _).sub_const _).const_mul _
  have ht := le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi 0 hj'.integrableOn tendsto_id) h₂
    (eventually_atTop.2 ⟨0,he⟩)
  have hjn : Integrable (fun t => f (-t)) volume := hj.comp_neg
  rw [integral_add hj.integrableOn hjn.integrableOn,integral_comp_neg_Ioi 0 f,
    neg_zero,←compl_Ioi,integral_add_compl measurableSet_Ioi hj] at ht
  unfold f at ht
  rw [integral_add_left_eq_self (fun y => p y*w (2*a) L y)] at ht
  apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*a by positivity)).trans_eq
  unfold V k
  simp only [mul_zero,neg_zero,exp_zero,arctan_one]
  field_simp
  ring

#print axioms integrated
end AppendixE.End.Heat.Upper
