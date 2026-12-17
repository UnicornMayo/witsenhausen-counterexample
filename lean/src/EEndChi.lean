import EEndChiKernel

/-! The overlap improvement is a rational polynomial in the tilt
and inverse spacing. Valid on both orientations of an edge. -/
noncomputable section
namespace AppendixE.End.Heat.Chi
open MeasureTheory Real Filter Topology Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 2900000
variable {a b s L : ℝ}

theorem quad {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1-0.964*x+0.375*x^2 := by
  have hp : 0 ≤ 1-0.964*x+0.375*x^2 := by linarith only [sq_nonneg (x-1.3),hx]
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
  have hs := mul_le_mul_of_nonneg_left (exp_three x) hp
  linarith only [hs,mul_nonneg hx (sq_nonneg (x-0.75)),pow_nonneg hx 3,
    pow_nonneg hx 4,pow_nonneg hx 5,hx]

def U (a b t : ℝ) := K (a*t)-0.964*b*(t^2*exp (-(a*t))-t^2*exp (-(3*a*t)))+
  0.375*b^2*(t^4*exp (-(a*t)))

def cap (a b : ℝ) := π-4*0.964*b*(52/27)/a^2+36*b^2/a^4

theorem integrable (ha : 0 < a) (b : ℝ) :
    IntegrableOn (U a b) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), U a b t) = cap a b/(4*a) := by
  obtain ⟨hi,h₁⟩ := base ha
  obtain ⟨hj,h₂⟩ := moment₂ ha
  obtain ⟨hk,h₃⟩ := moment₂ (show 0 < 3*a by positivity)
  obtain ⟨hl,h₄⟩ := moment₄ ha
  have hm : IntegrableOn (fun t => t^2*exp (-(a*t))-t^2*exp (-(3*a*t))) (Ioi 0) := hj.sub hk
  have hn : IntegrableOn (fun t => K (a*t)-0.964*b*(t^2*exp (-(a*t))-t^2*exp (-(3*a*t))))
      (Ioi 0) := hi.sub (hm.const_mul _)
  refine ⟨hn.add (hl.const_mul _),?_⟩
  unfold U
  rw [integral_add hn (hl.const_mul _),integral_sub hi (hm.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hj hk,h₁,h₂,h₃,h₄]
  unfold cap
  field_simp
  ring

theorem density (hb : 0 ≤ b) (he : b=(1-s^2)/2) (a t : ℝ) :
    Upper.total s t*K (a*t) ≤ 2*U a b t := by
  have h₁ : Upper.total s t ≤ 2*exp (-(b*t^2)) := by
    rw [he,show -((1-s^2)/2*t^2)= -t^2/2+(s*t)^2/2 by ring,exp_add]
    have hc := cosh_le_exp_half_sq (s*t)
    rw [cosh_eq] at hc
    unfold Upper.total Upper.rho
    rw [neg_sq,mul_neg]
    linarith only [mul_le_mul_of_nonneg_left hc (exp_pos (-t^2/2)).le]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (quad (mul_nonneg hb (sq_nonneg t))) (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ K (a*t) by unfold K;positivity)
  obtain ⟨h₄,h₅⟩ := squeeze (a*t)
  rw [←mul_assoc] at h₄
  unfold U
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ (mul_nonneg hb (sq_nonneg t)),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ b^2*t^4 by positivity)]

theorem corrected (ha : 0 < a) (hr : 2*a*(-s)=L) (hs : s^2 ≤ 1) :
    2*a*(∫ y, w (2*a) L y) ≤ phi 0*exp (-(a-s)^2/2)*cap a ((1-s^2)/2) := by
  let b := (1-s^2)/2
  let c := phi 0*exp (-(a-s)^2/2)
  let f (t : ℝ) := w (2*a) L (a-s+t)
  have hc : 0 ≤ c := mul_nonneg (phi_pos _).le (exp_pos _).le
  have hf : Integrable f volume := (int_w _ _).comp_add_left (a-s)
  have hg : Integrable (fun t => f (-t)) volume := hf.comp_neg
  obtain ⟨hi,hj⟩ := integrable ha b
  have ht : (∫ t in Ioi (0:ℝ), f t+f (-t)) ≤ ∫ t in Ioi (0:ℝ), (c*2)*U a b t := by
    apply integral_mono (hf.integrableOn.add hg.integrableOn) (hi.const_mul _)
    intro t
    have hw := density (show 0 ≤ b by unfold b;linarith) rfl a t
    simp only [Pi.add_apply,f]
    rw [Upper.shift hr rfl,Upper.shift hr rfl,mul_neg,K_even]
    unfold Upper.total at hw
    unfold c at *
    linarith only [mul_le_mul_of_nonneg_left hw hc]
  rw [integral_add hf.integrableOn hg.integrableOn,integral_comp_neg_Ioi 0 f,
    neg_zero,←compl_Ioi,integral_add_compl measurableSet_Ioi hf,integral_const_mul,hj] at ht
  unfold f at ht
  rw [integral_add_left_eq_self (w (2*a) L)] at ht
  apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*a by positivity)).trans_eq
  unfold c b
  field_simp
  ring

#print axioms corrected
end AppendixE.End.Heat.Chi
