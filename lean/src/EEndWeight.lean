import EEndPosterior

/-! The Gaussian two-point weight. A translation by half the gap
controls the negative half-line without a separate tail comparison. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set AppendixA
set_option maxHeartbeats 1600000

def W (t L v : ℝ) :=
  exp L * phi v * phi (v-t) / (exp L * phi v + phi (v-t))

def binary (t L : ℝ) := t^2 * ∫ v, W t L v

variable {t L R : ℝ}

theorem Wpos (t L v : ℝ) : 0 < W t L v := by
  unfold W
  have := phi_pos v
  have := phi_pos (v-t)
  positivity

theorem Wlogistic (t L v : ℝ) :
    W t L v = phi (v-t) / (1+exp (v*t-t^2/2-L)) := by
  have h := phi_pos v
  have h' := phi_pos (v-t)
  unfold W
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [phi_ratio,exp_sub _ L]
  field_simp

theorem Wupper (t L v : ℝ) : W t L v ≤ phi (v-t) := by
  rw [Wlogistic]
  exact div_le_self (phi_pos _).le (le_add_of_nonneg_right (exp_pos _).le)

theorem Wint (t L : ℝ) : Integrable (W t L) volume :=
  (Tail.int_phi.comp_sub_right t).mono_nonneg
    (show Measurable (W t L) by unfold W phi; fun_prop).aestronglyMeasurable
    (.of_forall fun x => (Wpos t L x).le)
    (.of_forall (Wupper t L))

theorem Wtilt (t L R : ℝ) : Integrable (fun v => W t L v * exp (R*v)) volume := by
  apply ((Tail.int_phi.comp_sub_right R).const_mul (exp (L+R^2/2))).mono_nonneg
    (by unfold W phi; fun_prop) (.of_forall fun v => mul_nonneg (Wpos _ _ _).le (exp_pos _).le)
  refine .of_forall fun v => ?_
  have h := phi_pos v
  have h' := phi_pos (v-t)
  have h₁ : W t L v ≤ exp L*phi v := by
    unfold W
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
  rw [phi_ratio, mul_right_comm, ← exp_add,
    show exp (L+R^2/2)*(phi v*exp (v*R-R^2/2)) =
      exp (L+R^2/2)*exp (v*R-R^2/2)*phi v by ring, ←exp_add]
  ring_nf

theorem Wtail (ht : 3.80 ≤ t) (hl : 0 ≤ L) (v : ℝ) (hv : v ≤ 0) :
    W t L v ≤ 0.04 * W t L (v+t/2) := by
  have hp : exp ((v+t/2)*t-t^2/2-L) ≤ 1 := exp_le_one_iff.mpr
    (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hv (show 0 ≤ t by linarith)])
  have he : 50 ≤ exp (-(v+t/2-t)^2/2-(-(v-t)^2/2)) := by
    calc
      _ ≤ exp 1 ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) (show (2.70:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 4
        norm_num only [show (2.70:ℝ)^4 = 53.1441 by norm_num] at this
        linarith
      _ = exp (4*1) := by rw [show (4:ℝ)=↑(4:ℕ) by norm_num, exp_nat_mul]
      _ ≤ _ := exp_le_exp.mpr (by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hv (show 0 ≤ t by linarith)])
  have hf : 50*phi (v-t) ≤ phi (v+t/2-t) := by
    unfold phi
    rw [←mul_div_assoc]
    rw [exp_sub] at he
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (exp_pos _)).mp he) (by positivity)
  apply le_trans (Wupper _ _ _)
  rw [Wlogistic,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hf,mul_le_mul_of_nonneg_left hp (phi_pos (v-t)).le]

theorem Wreflect (c : ℝ) (hc : c*t = t^2/2+L) (u : ℝ) :
    W t L (c-u) = W t L (c+u) * exp ((2*c-t)*u) := by
  rw [Wlogistic,Wlogistic,
    show (c-u)*t-t^2/2-L = -(u*t) by linarith only [hc],
    show (c+u)*t-t^2/2-L = u*t by linarith only [hc]]
  unfold phi
  rw [exp_neg,show 1+(exp (u*t))⁻¹ = (1+exp (u*t))/exp (u*t) by field_simp; ring]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,←exp_add,←exp_add]
  ring_nf

theorem Wpair (hr : 0 < R) (c : ℝ) (hc : c*t = t^2/2+L) (hh : R ≤ 2*c-t) (u : ℝ) :
    W t L (c+u)*exp (R*(c+u)) + W t L (c-u)*exp (R*(c-u)) ≤
    (W t L (c+u)+W t L (c-u))*exp (R*c) := by
  suffices H : ∀ z : ℝ, 0 ≤ z →
      W t L (c+z)*exp (R*(c+z)) + W t L (c-z)*exp (R*(c-z)) ≤
      (W t L (c+z)+W t L (c-z))*exp (R*c) by
    rcases le_total 0 u with h|h
    · exact H _ h
    · have hj := H _ (neg_nonneg.mpr h)
      rw [←sub_eq_add_neg, sub_neg_eq_add] at hj
      linarith only [hj]
  intro z hz
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh hz)
  have h₂ : 0 ≤ 1 - (exp (R*z))⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (one_le_exp_iff.mpr (by positivity)))
  rw [Wreflect _ hc,mul_add R,mul_sub R,exp_add,exp_sub]
  have hx : exp (R*z) + exp ((2*c-t)*z)/exp (R*z) ≤ 1+exp ((2*c-t)*z) := by
    have hy := mul_le_mul_of_nonneg_right h₁ h₂
    rw [mul_sub,mul_one,mul_inv_cancel₀ (exp_pos _).ne'] at hy
    rw [div_eq_mul_inv]
    linarith only [hy]
  rw [div_eq_mul_inv] at hx ⊢
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg (Wpos t L (c+z)).le (exp_pos (R*c)).le)]

theorem Wmgf (ht : 0 < t) (hr : 0 < R) (hl : R*t/2 ≤ L) :
    (∫ v, W t L v * exp (R*v)) ≤ (∫ v, W t L v) * exp (R*(t/2+L/t)) := by
  let c := t/2+L/t
  have hc : c*t = t^2/2+L := by unfold c; field_simp
  have hh : R ≤ 2*c-t := by
    rw [←mul_le_mul_iff_left₀ ht]
    linarith
  have hi := (Wtilt t L R).comp_add_left c
  have hj := (Wint t L).comp_add_left c
  have hf := integral_mono (hi.add hi.comp_neg) ((hj.add hj.comp_neg).mul_const (exp (R*c)))
    (fun x => by simpa only [Pi.add_apply,sub_eq_add_neg] using Wpair hr c hc hh x)
  simp only [Pi.add_apply] at hf
  rw [integral_add hi hi.comp_neg,integral_mul_const,integral_add hj hj.comp_neg,
    integral_neg_eq_self (fun x => W t L (c+x)*exp (R*(c+x))),
    integral_neg_eq_self (fun x => W t L (c+x)),
    integral_add_left_eq_self (fun x => W t L x*exp (R*x)),integral_add_left_eq_self] at hf
  dsimp [c] at hf
  linarith only [hf]

#print axioms Wmgf
#print axioms Wtail
end AppendixE.End
