import ALogPair
import ALogEvalP
import ALogEvalN

/-! Center the reciprocal integral at −(log w)/2 and majorize each side
by a finite sum of exponential moments. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set
set_option maxHeartbeats 2000000

def shift (a : ℝ) := -(log (w a))/2
def shifted (a t : ℝ) := 1/q a (shift a+t)
variable {a : ℝ}

lemma w_pos (ha : 0 ≤ a) : 0 < w a := by unfold w; positivity
lemma mp_pos (ha : 0 ≤ a) : 0 < mp a := by unfold mp d; positivity
lemma mn_pos (ha : 0 ≤ a) : 0 < mn a := by unfold mn; positivity
lemma D_pos (ha : 0 ≤ a) : 0 < D a := by unfold D; positivity

lemma X_sq (t : ℝ) : X t^2 = exp (-t) := by
  rw [X,pow_two,← exp_add]; congr 1; ring

lemma X_fourth (t : ℝ) : X t^4 = exp (-2*t) := by
  rw [show 4 = 2*2 by rfl,pow_mul,X_sq,pow_two,← exp_add]; congr 1; ring

lemma Cp_lower (ha : 0 ≤ a) (t : ℝ) : mp a ≤ Cp a t := by
  unfold Cp mp w
  rw [X_fourth]
  linarith only [lower_plus t,mul_nonneg ha (exp_pos (-2*t)).le]

lemma Cn_lower (ha : 0 ≤ a) (t : ℝ) : mn a ≤ Cn a t := by
  unfold Cn mn w d
  rw [X_fourth]
  linarith only [lower_minus t,mul_nonneg ha (exp_pos (-2*t)).le]

lemma shifted_constant (ha : 0 ≤ a) : d a ≤ a+shift a := by
  have h := log_le_sub_one_of_pos (w_pos ha)
  unfold d shift
  linarith only [h,show w a = 1+a/4 from rfl]

lemma shifted_scale (ha : 0 ≤ a) : √(w a) = exp (-shift a) := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).mp
  rw [sq_sqrt (w_pos ha).le,pow_two,← exp_add,shift,
    show -(-(log (w a))/2)+ -(-(log (w a))/2) = log (w a) by ring,exp_log (w_pos ha)]

lemma shifted_upper_p (ha : 0 ≤ a) (t : ℝ) :
    Cp a t ≤ q a (shift a+t)*√(w a)*X t^2 := by
  have hw : exp (-(shift a+t))*exp (-shift a)*exp (-t) = w a*exp (-2*t) := by
    rw [← exp_add,← exp_add,show -(shift a+t)+ -shift a+ -t = log (w a)+ -2*t by
      unfold shift; ring,exp_add,exp_log (w_pos ha)]
  have ho : exp (shift a+t)*exp (-shift a)*exp (-t) = 1 := by
    rw [← exp_add,← exp_add,show shift a+t+ -shift a+ -t = 0 by ring,exp_zero]
  rw [Cp,q,X_fourth,X_sq,shifted_scale ha]
  linarith only [hw,shifted_constant ha,congrArg (fun x => (a+(shift a+t))*x) ho]

lemma shifted_upper_n (ha : 0 ≤ a) (t : ℝ) :
    Cn a t ≤ q a (shift a+ -t)*√(w a)*X t^2 := by
  have hw : exp (-(shift a+ -t))*exp (-shift a)*exp (-t) = w a := by
    rw [← exp_add,← exp_add,show -(shift a+ -t)+ -shift a+ -t = log (w a) by
      unfold shift; ring,exp_log (w_pos ha)]
  have ho : exp (shift a+ -t)*exp (-shift a)*exp (-t) = exp (-2*t) := by
    rw [← exp_add,← exp_add,show shift a+ -t+ -shift a+ -t = -2*t by ring]
  rw [Cn,q,X_fourth,X_sq,shifted_scale ha]
  linarith only [hw,mul_le_mul_of_nonneg_right (shifted_constant ha) (exp_pos (-2*t)).le,
    congrArg (fun x => (a+(shift a+ -t))*x) ho]

lemma trial {m C b t : ℝ} (_ha : 0 ≤ a) (hm : 0 < m) (hb : 0 < b)
    (hc : m ≤ C) (hu : C ≤ b*√(w a)*X t^2) (P : ℝ) :
    (m*D a^2)*(1/b) ≤ √(w a)*major a m C P t := by
  have hp := hm.trans_le hc
  have h1 : (m*D a^2)*(1/b) ≤ √(w a)*X t^2*(m*D a^2/C) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (D a))]
  have h2 : m*D a^2/C ≤ D a^2+(C-m)*P*(C*P-2*D a) := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (D a-C*P))]
  apply h1.trans
  rw [major,← mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma upper_p (ha : 0 ≤ a) (t : ℝ) :
    (mp a*D a^2)*shifted a t ≤ √(w a)*major a (mp a) (Cp a t) (Pp t) t :=
  trial ha (mp_pos ha) (q_pos ha _) (Cp_lower ha t) (shifted_upper_p ha t) (Pp t)

lemma upper_n (ha : 0 ≤ a) (t : ℝ) :
    (mn a*D a^2)*shifted a (-t) ≤ √(w a)*major a (mn a) (Cn a t) (Pn t) t :=
  trial ha (mn_pos ha) (q_pos ha _) (Cn_lower ha t) (shifted_upper_n ha t) (Pn t)

theorem major_bound (ha : 0 ≤ a) :
    mp a*mn a*D a^2*I a ≤ √(w a)*(mn a*Np a + mp a*Nn a) := by
  have hi : Integrable (shifted a) := (q_integrable ha).comp_add_left _
  have hp := integral_mono (μ:=volume.restrict (Ioi (0:ℝ)))
    (hi.integrableOn.const_mul (mp a*D a^2)) ((eval_p a).1.const_mul (√(w a))) (upper_p ha)
  have hn := integral_mono (μ:=volume.restrict (Ioi (0:ℝ)))
    (hi.comp_neg.integrableOn.const_mul (mn a*D a^2)) ((eval_n a).1.const_mul (√(w a))) (upper_n ha)
  rw [integral_const_mul,integral_const_mul,(eval_p a).2] at hp
  rw [integral_const_mul,integral_const_mul,(eval_n a).2,integral_comp_neg_Ioi,neg_zero] at hn
  have he : I a = ∫ t, shifted a t :=
    (integral_add_left_eq_self (fun z => 1/q a z) (shift a)).symm
  rw [he,← integral_add_compl measurableSet_Ioi hi,compl_Ioi]
  linarith only [mul_le_mul_of_nonneg_left hp (mn_pos ha).le,
    mul_le_mul_of_nonneg_left hn (mp_pos ha).le]

#print axioms major_bound
end AppendixA.LogIntegral
