import ContactIntegral
import AAction

/-! Risk derivative and minimizing displacements at an arbitrary stationary action.
The polynomial test of degree seven has the same weight as the test in Appendix D. -/
noncomputable section
namespace AppendixD
open MeasureTheory AppendixA Real
set_option maxHeartbeats 1400000

variable {g : ℝ → ℝ} {m s x t : ℝ}

theorem normal_phi (y : ℝ) : NormalTail.φ y = phi y := by
  unfold NormalTail.φ NormalTail.c phi
  rw [show π/(1/2) = 2*π by ring,show -(1/2)*y^2 = -y^2/2 by ring]
  ring

theorem translated_data (hg : Estimator g) (hm : AppendixA.slope g m = 0) (t : ℝ) :
    Contact.Data Contact.normal (fun y => g (m+t+y)-m) t (risk g m)
      (AppendixA.slope g (m+t)) := by
  have hc : Contact.Eval (fun y => riskAt g m (y+t)) (risk g m) :=
    ⟨(hg.int_risk m).comp_add_right t,integral_add_right_eq_self (riskAt g m) t⟩
  have hd : Contact.Eval (fun y => slopeAt g m (y+t)) 0 :=
    ⟨(hg.int_slope m).comp_add_right t,(integral_add_right_eq_self (slopeAt g m) t).trans hm⟩
  have he : Contact.Eval (slopeAt g (m+t)) (AppendixA.slope g (m+t)) :=
    ⟨hg.int_slope _,rfl⟩
  apply Contact.risk_data
  · exact hc.convert (fun y => by rw [riskAt,err,normal_phi,
      show m+(y+t)=m+t+y by ring]) rfl
  · exact hd.convert (fun y => by rw [slopeAt,err,normal_phi,
      show m+(y+t)=m+t+y by ring]) rfl
  · exact he.convert (fun y => by rw [slopeAt,err,normal_phi,sub_add_eq_sub_sub]) rfl

theorem risk_derivative (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (ht : 0 < t) (hu : t ≤ 0.59) :
    0.5223+3.68*(0.17-risk g m) < AppendixA.slope g (m+t)/t := by
  have hb : t^2 ≤ Contact.pivot := pow_le_pow_left₀ ht.le (by linarith : t ≤ 59/100) _
  have hq : 0.68 ≤ Contact.weight t := by
    unfold Contact.weight
    unfold Contact.pivot at hb
    nlinarith [sq_nonneg (1-t^2/2-0.825)]
  have hs := (Contact.slope_range (sq_nonneg t) (by nlinarith)).2
  have hP : 0.5223 < Contact.P (t^2) := by
    rw [Contact.secant]
    linarith only [Contact.at_pivot,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb)
      (show Contact.slope (t^2) ≤ 0 by linarith)]
  rw [lt_div_iff₀' ht]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ ht)
    (Contact.force ht (by linarith) (translated_data hg hm t))
  linarith only [hP,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hp)]

theorem risk_derivative_middle (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (ht : 0.59 ≤ t) (hu : t ≤ 1.10) :
    0.308 < AppendixA.slope g (m+t) := by
  have h := Contact.endpoints (by linarith : 59/100 ≤ t) (by linarith)
  exact lt_of_lt_of_le (by linarith : (0.308:ℝ) < t*Contact.P (t^2))
    (Contact.force_base (by linarith) (by linarith) (by linarith) (translated_data hg hm t))

theorem risk_derivative_endpoint (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) : 0.4226 < AppendixA.slope g (m+1.10) := by
  rw [show (1.10:ℝ)=11/10 by norm_num, show (0.4226:ℝ) = 4226/10000 by norm_num]
  exact Contact.final_endpoint.trans_le
    (Contact.force_base (by norm_num) le_rfl (by linarith) (translated_data hg hm _))

theorem displacement (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : m ≤ s) (hu : s-m ≤ 0.59) :
    s-m ≤ 0.133*(x-m) ∧ (risk g m ≤ 0.11 → s-m ≤ 0.098*(x-m)) := by
  have hd := hs.first hg
  rcases ht.eq_or_lt with h|h
  · subst s
    constructor
    · linarith
    intro _
    linarith
  have hr := risk_derivative hg hm hp (sub_pos.mpr h) hu
  rw [add_sub_cancel,lt_div_iff₀ (sub_pos.mpr h)] at hr
  constructor
  · linarith only [hr,hd,h,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h.le)]
  intro hk
  linarith only [hr,hd,h,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h.le)]

#print axioms translated_data
#print axioms risk_derivative
#print axioms risk_derivative_middle
#print axioms risk_derivative_endpoint
#print axioms displacement
end AppendixD
