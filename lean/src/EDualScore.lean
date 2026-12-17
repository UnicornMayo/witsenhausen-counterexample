import EDualWeight

noncomputable section
namespace AppendixE.Dual
open Real End.Heat AppendixA
set_option maxHeartbeats 3200000
variable {x d L t : ℝ}

def bump (t : ℝ) := t+t^2/2
theorem bump_nn (ht : 0 ≤ t) : 0 ≤ bump t := by unfold bump;positivity
theorem bump_exp (ht : 0 ≤ t) : 1+bump t ≤ exp t := by
  unfold bump;linarith only [exp_three t,pow_nonneg ht 3]

theorem score_base (hd : 0 ≤ d) (L x : ℝ) : x-d ≤ H d L x := by
  have hr : 0 < ratio d L x := exp_pos _
  rw [H,sub_eq_add_neg,add_le_add_iff_left,le_div_iff₀ (by positivity)]
  linarith

theorem score_neg (hd : 5.8 ≤ d) (hL : d*(2.2-d/2) ≤ L) (hx : x ≤ 0) :
    H d L x ≤ x-0.9*d := by
  have hp : 0 ≤ d := by linarith
  have ht : 19 ≤ ratio d L x := by
    have he : (12:ℝ) ≤ L-d*(x-d/2) := by
      linarith only [hd,hL,mul_nonpos_of_nonneg_of_nonpos hp hx]
    exact le_trans (by norm_num [bump] : 19 ≤ 1+bump 12) ((bump_exp (by norm_num)).trans (exp_le_exp.mpr he))
  rw [H,sub_eq_add_neg x,add_le_add_iff_left,div_le_iff₀ (by linarith : 0 < 1+ratio d L x)]
  linarith only [mul_le_mul_of_nonneg_left ht hp]

theorem score_lo (hd : 0 ≤ d) (ht : 0 ≤ t) (hh : t ≤ L-d*(x-d/2)) :
    H d L x ≤ x-d*bump t/(2+bump t) := by
  have hv := bump_nn ht
  have ha : 1+bump t ≤ ratio d L x := (bump_exp ht).trans (exp_le_exp.mpr hh)
  have hr : 0 < ratio d L x := exp_pos _
  rw [H,sub_eq_add_neg x,add_le_add_iff_left,←neg_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ha hd]

theorem score_hi (hd : 0 ≤ d) (ht : 0 ≤ t) (hh : t ≤ -(L-d*(x-d/2))) :
    x+d*bump t/(2+bump t) ≤ H d L x := by
  have hv := bump_nn ht
  have ha : 1+bump t ≤ (ratio d L x)⁻¹ := by
    rw [ratio,←exp_neg];exact (bump_exp ht).trans (exp_le_exp.mpr hh)
  have hr : 0 < ratio d L x := exp_pos _
  rw [←one_div,le_div_iff₀ hr] at ha
  rw [H,add_le_add_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ha hd]

theorem score_tangent (hd : 0 ≤ d) (ht : t ≤ 0) (hh : t ≤ -(L-d*(x-d/2))) :
    x+d*t/2 ≤ H d L x := by
  have h := (Barrier.tangent ht).trans (Barrier.monotone hh)
  rw [exp_neg] at h
  have ht' : exp (L-d*(x-d/2)) > 0 := exp_pos _
  rw [show (exp (L-d*(x-d/2)))⁻¹/(1+(exp (L-d*(x-d/2)))⁻¹) =
    1/(1+ratio d L x) by rw [ratio];field_simp;ring] at h
  have hr : 0 < ratio d L x := exp_pos _
  rw [le_div_iff₀ (by positivity)] at h
  rw [H,add_le_add_iff_left,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hd]

#print axioms score_tangent
end AppendixE.Dual
