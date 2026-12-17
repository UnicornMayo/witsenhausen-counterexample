import EEndUpperIntegral
import EEndIncomingPoly

/-! Uniform absolute and relative bounds when the reference neighbor
has at least as much mass. -/
noncomputable section
namespace AppendixE.End.Heat.Upper
open MeasureTheory Real Set AppendixA
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {a L s x : ℝ}

theorem norm_le : phi 0 ≤ 0.399 := by
  have hb : 2.5065 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [pi_gt_d4])
  unfold phi
  rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,div_le_iff₀ (by positivity)]
  linarith only [hb]

theorem constant_le : π*phi 0 ≤ 1.254 := by
  exact (mul_le_mul pi_lt_d4.le norm_le (phi_pos _).le (by norm_num)).trans (by norm_num)

theorem cap {z m : ℝ} (_hx : 2.70 ≤ x) (hm : 0 ≤ m)
    (hz : z ≤ m*(1+2.70*(x-2.70))) :
    phi 0*exp (-x^2/2)*z ≤ 0.01046*m := by
  have hs : exp (-(2.70:ℝ)^2/2) ≤ 0.0262 := by
    apply Finish.exp_upper <;> norm_num [Finish.trial]
  have ht : 1+2.70*(x-2.70) ≤ exp (x^2/2-2.70^2/2) := by
    linarith only [sq_nonneg (x-2.70),add_one_le_exp (x^2/2-2.70^2/2)]
  have h₁ := hz.trans (mul_le_mul_of_nonneg_left ht hm)
  have h₂ := (mul_le_mul norm_le hs (exp_pos _).le (by norm_num)).trans
    (by norm_num : (0.399:ℝ)*0.0262 ≤ 0.01046)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (phi_pos 0).le (exp_pos (-x^2/2)).le)
  rw [mul_mul_mul_comm _ _ m,←exp_add,show -x^2/2+(x^2/2-2.70^2/2) =
    -(2.70:ℝ)^2/2 by ring] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hm]

theorem bounds (ha : 3.25 ≤ a) (hu : a ≤ 3.70) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : 2*a*(-s)=L) (he : x=a-s) (hx : 2.70 ≤ x) :
    alpha (2*a) L ≤ 0.48 ∧ beta (2*a) L ≤ 0.48 := by
  have ha' : 0 < a := by linarith
  have h₁ := integrated ha' hr he (p:=p₂ (2*a)) (int₂ _ _) (by norm_num)
    (fun _ ht => incoming₂ ha hu hx hs hs' ht)
  have h₂ := integrated ha' hr he (p:=p₃ (2*a)) (int₃ _ _) (by norm_num)
    (incoming_beta ha hu hx he hs hs')
  have hp := pow_le_pow_left₀ (by norm_num) ha 2
  have hw : 8*18/a^2 ≤ 13.7 := by rw [div_le_iff₀ (by positivity)];linarith
  have hv : 8*106/a^2 ≤ 81 := by rw [div_le_iff₀ (by positivity)];linarith
  have ht := h₁.trans (cap hx (by norm_num : (0:ℝ) ≤ 90)
    (by linarith only [hw,hx,mul_le_mul_of_nonneg_right pi_lt_d4.le
                        (show 0 ≤ 24.2+18*(x-2.70) by linarith)]))
  have hj := h₂.trans (cap hx (by norm_num : (0:ℝ) ≤ 200)
    (by linarith only [hv,hx,mul_le_mul_of_nonneg_right pi_lt_d4.le
                        (show 0 ≤ 36+90*(x-2.70) by linarith)]))
  unfold alpha beta
  exact ⟨by linarith only [ht],by linarith only [hj]⟩

theorem relative (ha : 3.43 ≤ a) (hu : a ≤ 3.70) (hs : 0.33 ≤ s) (hs' : s ≤ 1)
    (hr : 2*a*(-s)=L) (he : x=a-s) (hx : 2.70 ≤ x) :
    beta (2*a) L ≤ 5.5*(2*a*∫ y, (2*a-y)*w (2*a) L y) := by
  have ha' : 0 < a := by linarith
  have hi : Integrable (fun y => (2*a-y)*w (2*a) L y) volume := by
    convert int_poly (2*a) L (2*a) (-1) 0 0 0 using 1
    funext y
    unfold Free.quartic
    ring
  have he' : (fun y => adj a 33 y*w (2*a) L y) =
      (fun y => p₃ (2*a) y*w (2*a) L y-33*((2*a-y)*w (2*a) L y)) := by
    funext y;unfold adj;ring
  have hi' : Integrable (fun y => adj a 33 y*w (2*a) L y) volume := by
    rw [he']
    exact (int₃ _ _).sub (hi.const_mul _)
  have h₁ := integrated ha' hr he (p:=adj a 33) hi' (by norm_num)
    (incoming_relative ha hu hx he hs hs')
  have h₂ : π*(-38)+8*160/a^2 ≤ 0 := by
    have hv : 8*160/a^2 ≤ 110 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (by norm_num) ha 2]
    linarith only [hv,pi_gt_d4]
  have h₃ := h₁.trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (phi_pos _).le (exp_pos _).le) h₂)
  rw [he',integral_sub (int₃ _ _) (hi.const_mul _),integral_const_mul] at h₃
  unfold beta
  linarith only [h₃]

#print axioms bounds
#print axioms relative
end AppendixE.End.Heat.Upper
