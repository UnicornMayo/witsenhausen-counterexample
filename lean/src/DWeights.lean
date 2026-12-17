import DMomentTest
import DMomentValues

noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory AppendixD.Tilt
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {a b r c t A B L U y : ℝ}

theorem upper_unit {x : ℝ} (hx : x ≤ 1) : exp x ≤ P6 x+2/5040 := by
  apply (upper (by linarith : x ≤ 4.1)).trans
  linarith only [pow_le_pow_left₀ (le_max_right x 0) (max_le hx (by norm_num)) 7]

theorem variance_weight {b : ℝ} (hl : 3.425 ≤ b) (hu : b ≤ 4.375) :
    test (fun x => (x+1.5)^2) 4.78 (wt 7.525) (-4.375) b ≤ 0 := by
  rw [test_formula (by fun_prop) (by unfold wt; fun_prop)]
  have h₁ : (∫ x in Icc (-4.375) b, (x+1.5)^2*wt 7.525 x) ≤ 44.25 := by
    have h : Continuous (fun x => (x+1.5)^2*wt 7.525 x) := by unfold wt; fun_prop
    apply (setIntegral_mono_set (h.integrableOn_Icc (a:=-4.375) (b:=4.375))
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le)
      (Filter.Eventually.of_forall (Icc_subset_Icc_right hu))).trans
    refine (compare_int h (by unfold P6; fun_prop) varNum ?_).trans (by norm_num)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold wt
    rw [show -(7.525:ℝ)/25 = -0.301 by norm_num]
    exact upper_unit (by linarith only [hx.1,sq_nonneg (x+4.375)])
  have h₂ : 9.72 ≤ ∫ x in Icc (-4.375) b, wt 7.525 x := by
    have h : Continuous (wt 7.525) := by unfold wt; fun_prop
    apply le_trans _ (setIntegral_mono_set (h.integrableOn_Icc (a:=-4.375) (b:=b))
      (Filter.Eventually.of_forall fun x => (exp_pos _).le)
      (Filter.Eventually.of_forall (Icc_subset_Icc_right hl)))
    have hn := varDen
    apply le_trans _ (setIntegral_mono_on (f:=fun x => P7 ((-0.301)*x-x^2/50))
      (Continuous.integrableOn_Icc (by unfold P7; fun_prop)) h.integrableOn_Icc measurableSet_Icc ?_)
    · rw [hn]; norm_num
    intro x _
    unfold wt
    rw [show -(7.525:ℝ)/25 = -0.301 by norm_num]
    exact lower _
  linarith only [h₁,h₂]

theorem exterior_state {L U : ℝ} (h : L < U) (ha : 3.15 ≤ L) (hb : U-L ≤ 8.75) :
    stateVar L U ≤ 4.78 := by
  rcases le_total (U-L) 7.80 with hw|hw
  · apply (state_bound h).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h.le) hw 2]
  have hs := state_shift (L:=3.15) (U:=3.15+(U-L)) (d:=L-3.15)
    (by linarith) (by linarith) (by linarith)
  rw [show 3.15+(L-3.15) = L by ring,show 3.15+(U-L)+(L-3.15) = U by ring] at hs
  apply hs.trans
  have ht : 3.15 < 3.15+(U-L) := by linarith
  have hh := test_le (L:=3.15) (U:=3.15+(U-L)) (by fun_prop) ht
    (by norm_num) (by ring : 3.15+(U-L) = (U-L-4.375)+7.525)
    (variance_weight (by linarith) (by linarith))
  have he : (fun x : ℝ => (x-7.525+1.5)^2) = fun x => (x-6.025)^2 := by ext; ring
  let _ := group_prob ht
  rw [he,(group_id _ _).square 6.025] at hh
  unfold stateVar
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hh

theorem positive_weight : test (fun x => max x 0) 0.73 (wt 7.50) (-2.08) 4.40 ≤ 0 := by
  rw [test_formula (by fun_prop) (by unfold wt; fun_prop)]
  have ha : (∫ x in Icc (-2.08) 4.40, max x 0*wt 7.50 x) ≤ 3.65 := by
    rw [split_int (by unfold wt; fun_prop) (by norm_num) (by norm_num)]
    have he : (∫ x in Icc (-2.08) 0, max x 0*wt 7.50 x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      simp [max_eq_right hx.2]
    rw [he,zero_add]
    refine (compare_int (by unfold wt; fun_prop) (by unfold P6; fun_prop) posNum ?_).trans
      (by norm_num)
    intro x hx
    rw [max_eq_left hx.1,wt,show -(7.50:ℝ)/25 = -0.30 by norm_num]
    exact mul_le_mul_of_nonneg_left (upper_unit (by nlinarith [hx.1])) hx.1
  have hb : 5.03 ≤ ∫ x in Icc (-2.08) 4.40, wt 7.50 x := by
    apply le_trans _ (setIntegral_mono_on (f:=fun x => P7 ((-0.30)*x-x^2/50))
      (Continuous.integrableOn_Icc (by unfold P7; fun_prop))
      (Continuous.integrableOn_Icc (by unfold wt; fun_prop)) measurableSet_Icc ?_)
    · rw [posDen]; norm_num
    intro x _
    unfold wt
    rw [show -(7.50:ℝ)/25 = -0.30 by norm_num]
    exact lower _
  linarith only [ha,hb]
#print axioms exterior_state
#print axioms positive_weight
end AppendixD.Bayes
