import EEndMinorant

/-! Integrated quadratic lower support. A single explicit primitive
uses that the logistic second moment is at most 32 before normalization. -/
noncomputable section
namespace AppendixE.End.Heat.Support
open MeasureTheory Real Filter Topology Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

def U (a c t : ℝ) := (2/a)*(c*arctan (exp (a*t))+
  0.47*a^3*(t^2+2*t/a+2/a^2)*exp (-(a*t)))

theorem deriv_U {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    HasDerivAt (U a c) (2*c*K (a*t)-0.94*a^3*t^2*exp (-(a*t))) t := by
  have h := hasDerivAt_id' t
  have h₁ := ((hasDerivAt_arctan _).comp t (h.const_mul a).exp).const_mul c
  have h₂ := (((h.pow 2).add ((h.const_mul 2).div_const a)).add_const (2/a^2)).const_mul (0.47*a^3)
  have h₃ := (h.const_mul a).neg.exp
  refine ((h₁.add (h₂.mul h₃)).const_mul (2/a)).congr_deriv ?_
  simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply]
  unfold K
  field_simp
  ring

def scale (a L : ℝ) := phi 0 * exp (-(2*a)^2/8-L/2)

theorem scale_pos (a L : ℝ) : 0 < scale a L := mul_pos (phi_pos _) (exp_pos _)

variable {a L r : ℝ}

theorem shifted (ha : 3.24 ≤ a) (hb : a < 3.72) (hr : 2*a*r = L) (t : ℝ) :
    scale a L*(Q a (r+t)*K (a*t)) ≤ p₂ (2*a) (a+r+t)*w (2*a) L (a+r+t) := by
  have he := representation hr t
  rw [show 2*a/2=a by ring,show 2*a*t/2=a*t by ring] at he
  have hp : p₂ (2*a) (a+r+t) = P a (r+t) := by unfold p₂ P;ring
  rw [hp,he]
  have hs : 0 ≤ K (a*t) := by unfold K;positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (support ha hb (r+t)) hs)
    (scale_pos a L).le).trans_eq
  unfold scale
  ring

def f (a L r t : ℝ) := p₂ (2*a) (a+r+t)*w (2*a) L (a+r+t)

theorem paired (ha : 3.24 ≤ a) (hb : a < 3.72) (hr : 2*a*r=L) (t : ℝ) :
    scale a L*(2*Q a r*K (a*t)-0.94*a^3*t^2*exp (-(a*t))) ≤ f a L r t+f a L r (-t) := by
  have h₁ := shifted ha hb hr t
  have h₂ := shifted ha hb hr (-t)
  rw [mul_neg,K_even] at h₂
  have hs : K (a*t) ≤ exp (-(a*t)) := by
    rw [K,exp_neg,div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have hn : 0 ≤ scale a L*0.94*a^3*t^2 := by
    have hh := scale_pos a L
    have hx : 0 ≤ a := by linarith
    positivity
  unfold Q at h₁ h₂ ⊢
  unfold f
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hs hn]

theorem integrated (ha : 3.24 ≤ a) (hb : a < 3.72) (hr : 2*a*r=L) :
    scale a L/2*(π*Q a r-0.47*a*8) ≤ alpha (2*a) L := by
  have hp : 0 < a := by linarith
  have hs := scale_pos a L
  have hi : Integrable (f a L r) volume := (int₂ (2*a) L).comp_add_left (a+r)
  have hj : Integrable (fun t => f a L r t+f a L r (-t)) volume := hi.add hi.comp_neg
  let F (t : ℝ) := scale a L*((2/a)*(Q a r*arctan (exp (a*t)))-U a (Q a r) 0)
  have he (b : ℝ) (hh : 0 ≤ b) :
      F b ≤ ∫ t in (0:ℝ)..b, f a L r t+f a L r (-t) := by
    have d (x : ℝ) := (deriv_U hp (Q a r) x).const_mul (scale a L)
    apply le_trans _ (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hh
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) hj.integrableOn (fun x _ => paired ha hb hr x))
    unfold F
    rw [mul_sub]
    apply sub_le_sub _ le_rfl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by positivity : 0 ≤ 0.47*a^3*(b^2+2*b/a+2/a^2)*exp (-(a*b)))) (by positivity)) hs.le
  have h₁ : Tendsto (fun x : ℝ => arctan (exp (a*x))) atTop (𝓝 (π/2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp))
  have h₂ : Tendsto F atTop (𝓝 (scale a L*((2/a)*(Q a r*(π/2))-U a (Q a r) 0))) :=
    (((h₁.const_mul _).const_mul _).sub_const _).const_mul _
  have ht := le_of_tendsto_of_tendsto h₂
    (intervalIntegral_tendsto_integral_Ioi 0 hj.integrableOn tendsto_id)
    (eventually_atTop.2 ⟨0,he⟩)
  have hj' : Integrable (fun x => f a L r (-x)) volume := hi.comp_neg
  rw [integral_add hi.integrableOn hj'.integrableOn,integral_comp_neg_Ioi 0 (f a L r),
    neg_zero,←compl_Ioi,integral_add_compl measurableSet_Ioi hi] at ht
  unfold f at ht
  rw [integral_add_left_eq_self (fun x => p₂ (2*a) x*w (2*a) L x)] at ht
  rw [alpha,show 2*a/2=a by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hp.le)
  unfold U
  simp only [mul_zero,neg_zero,exp_zero,arctan_one]
  exact le_of_eq (by field_simp;ring)

#print axioms integrated
end AppendixE.End.Heat.Support
