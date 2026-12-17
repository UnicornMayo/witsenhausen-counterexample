import EEndFarGeometry

/-! Incoming atomic charge, controlled by the center of the overlap.
The same pairing controls the cubic coefficient relative to this
charge. -/
noncomputable section
namespace AppendixE.End.Heat.Upper
open MeasureTheory Real AppendixA
set_option maxHeartbeats 2000000

theorem atomic {a L s x : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : 2*a*(-s)=L) (he : x=a-s) :
    2*a*(∫ y, (2*a-y)*w (2*a) L y) ≤ 1.254*exp (-x^2/2)*(2*a-x) := by
  have hi : Integrable (fun y => (2*a-y)*w (2*a) L y) volume := by
    convert int_poly (2*a) L (2*a) (-1) 0 0 0 using 1
    funext y;unfold Free.quartic;ring
  have hp : 0 ≤ 2*a-x := by linarith
  have hh : ∀ t, 0 ≤ t → cond s t (fun r => 2*a-(x+r)) ≤ 2*(2*a-x)+2*0*t^2 := by
    intro t ht
    obtain ⟨_,h₁,_,h₂,_⟩ := paired hs hs' ht
    unfold cond total odd at *
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hp]
  have h := integrated ha hr he (p:=fun y => 2*a-y) hi (d:=0) le_rfl hh
  rw [mul_zero,zero_div,add_zero] at h
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_right constant_le (mul_nonneg (exp_pos (-x^2/2)).le hp)]

#print axioms atomic
end AppendixE.End.Heat.Upper

namespace AppendixE.End.Ref.Late
open Real AppendixA Set
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

theorem atomic_magnitude {x d τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 9)
    (hx : 2.8997-0.0175*τ ≤ x) (hd : d-x ≤ 3.979+0.077*τ) :
    1.254*exp (-x^2/2)*(d-x) ≤ 0.075+0.011*τ := by
  have h₁ : 1.254*exp (-(2.8997:ℝ)^2/2) ≤ 0.0188 := by
    have hh : exp (-(2.8997:ℝ)^2/2) ≤ 0.01499 := by
      apply Finish.exp_upper <;> norm_num [Finish.trial]
    linarith only [hh]
  have h₂ : -x^2/2 ≤ -(2.8997:ℝ)^2/2+0.051*τ := by
    linarith only [hx,sq_nonneg (x-2.8997),ht]
  have h₃ : 3.979+0.077*τ ≤ 3.979*exp (0.020*τ) := by
    linarith only [ht,add_one_le_exp (0.020*τ)]
  have h₄ : exp (0.071*τ) ≤ 1+0.101*τ := by
    have hh : exp (0.639:ℝ) ≤ 1.90 := by
      apply Finish.exp_upper <;> norm_num [Finish.trial]
    have hs := convexOn_exp.2 (mem_univ 0) (mem_univ (0.639:ℝ))
      (show 0 ≤ 1-τ/9 by linarith) (show 0 ≤ τ/9 by positivity) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_zero,
      show (1-τ/9)*0+τ/9*0.639=0.071*τ by ring] at hs
    linarith only [hs,ht,mul_le_mul_of_nonneg_left hh ht]
  have hv := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) (by norm_num : (0:ℝ) ≤ 1.254)
  rw [exp_add,←mul_assoc] at hv
  have hp := hv.trans (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_left hd (by positivity))
  apply le_trans (mul_le_mul hp h₃ (by positivity) (by positivity))
  rw [mul_mul_mul_comm,←exp_add,show 0.051*τ+0.020*τ=0.071*τ by ring]
  linarith only [ht,h₄]

theorem incoming17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    A (-z) ≤ 0.075+0.011*(z-17) ∧ beta (-z) ≤ 5.5*A (-z) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center_in hl hu
  let d := N (-z)- -z
  let s := -L (-z)/d
  let x := d/2-s
  have ha : 3.43 ≤ d/2 := by unfold d;linarith [(gap_in hl hu).1]
  have hb : d/2 ≤ 3.70 := by unfold d;linarith [incoming_gaps (z:=-z) (by linarith) (by linarith)]
  have hp : 0 < d := by linarith
  have hr : 2*(d/2)*(-s)=L (-z) := by unfold s;field_simp
  have hh : 2.70 ≤ x := by
    change 2.8997-0.0175*(z-17) ≤ x at h₃
    linarith
  have hi := Heat.Upper.atomic (a:=d/2) (by linarith) (by linarith : 0 ≤ s)
    h₂ hr (show x=d/2-s from rfl)
  have hj := Heat.Upper.relative ha hb h₁ h₂ hr rfl hh
  rw [show 2*(d/2)=d by ring] at hi hj
  exact ⟨hi.trans (atomic_magnitude (by linarith) (by linarith) h₃ h₄),hj⟩

#print axioms incoming17
end AppendixE.End.Ref.Late
