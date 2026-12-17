import ACentral
import APairMass
noncomputable section
namespace AppendixA
open Real
set_option maxHeartbeats 1500000

theorem baseD_pos {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) : 0 < baseD t y := by
  unfold baseD
  linarith only [Real.add_one_le_exp (t*y-t^2/2), show t^2 ≤ 0.46^2 by nlinarith]

namespace Center
def factor (t y : ℝ) := 1+1.5*((t*y)^2/2)-t^2/2

theorem basic {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y^2 ≤ 4) :
    0 < denom mask (coeff t) t y ∧
    factor t y * (t^2*M t y) ≤ (exp (t^2/2)*baseD t y) *
      (exp (t^2/2)*denom mask (coeff t) t y*(1+exp (5-y^2))) := by
  have hq : t^2/2 ≤ 0.106 := by nlinarith
  have hx : (t*y)^2 ≤ 8*(t^2/2) := by nlinarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have hw : 2.7 ≤ exp (5-y^2) :=
    le_trans (by linarith [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) (exp_le_exp.mpr (by linarith))
  have hid : t^2*M t y = exp (5-y^2)+(t*y)^2/2-(coeff t-1+t^2/2) := by
    unfold M coeff
    field_simp
    ring
  have hd : 0.9*exp (5-y^2) ≤ t^2*M t y := by
    linarith only [hid,sq_nonneg (t*y), coeff_le t ht hu,hq,hw]
  have hd' : t^2*M t y ≤ 1.5*exp (5-y^2) := by
    linarith only [hid,coeff_pos t ht hu,hx,hq,hw]
  have he : exp (t^2/2)*baseD t y = exp (t*y)-t*y*exp (t^2/2) := by
    unfold baseD
    rw [mul_sub,← exp_add,show t^2/2 + (t*y - t^2/2) = t*y by ring, mul_comm (exp _)]
  have hf : exp (t^2/2)*denom mask (coeff t) t y*(1+exp (5-y^2)) =
      exp (t^2/2)*baseD t y*(1+exp (5-y^2))-exp (t^2/2)*coeff t := by
    unfold denom mask baseD
    field_simp
  have hl : 1+(t*y)^2/2-t^2/2/3 ≤ exp (t^2/2)*baseD t y := by
    rw [he]; exact shifted_lower (by positivity) hq hx
  have ha := prod_lower (by positivity) (by positivity) hq hw hd hd'
    (coeff_pos t ht hu) (coeff_le t ht hu) hid hl
  rw [← hf] at ha
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left ha.1 (by positivity)) (exp_pos _).le,ha.2⟩

theorem paid {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y^2 ≤ 4) :
    excess t y * (factor t y * (t^2*M t y)) ≤
      coeff t * (exp (t*y)-exp (t^2/2))^2 := by

  have hd := basic ht hu hy
  have hb := baseD_pos ht hu y
  have hm : 0 < mask y := by unfold mask; positivity
  have hb' := coeff_pos t ht hu
  have hn : denom mask (coeff t) t y ≤ baseD t y :=
    sub_le_self _ (mul_nonneg hb'.le hm.le)
  have hn' : 0 ≤ excess t y :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _) hd.1 hn)
  refine le_trans (mul_le_mul_of_nonneg_left hd.2 hn') (le_of_eq ?_)
  have hid : exp (t*y)-exp (t^2/2) = exp (t^2/2)*U t y := by
    unfold U
    rw [mul_sub,← exp_add,show t^2/2 + (t*y - t^2/2) = t*y by ring,mul_one]
  rw [hid]
  have hz := hd.1.ne'
  unfold excess
  field_simp
  have hdiff : baseD t y - denom mask (coeff t) t y = coeff t * mask y := by
    unfold baseD denom; ring
  have hW : mask y * (1+exp (5-y^2)) = 1 := by unfold mask; field_simp
  linear_combination (U t y)^2 * (1+exp (5-y^2))*hdiff + (U t y)^2 * coeff t * hW
end Center
end AppendixA

namespace AppendixA
open Real Center

theorem paired_central {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46)
    (hy : y^2 ≤ 4) :
    (excess t y+excess t (-y))/2 ≤
      (1.062*coeff t*y^2 + 1.25*coeff t*(t^2/2)^2/t^2 * (1-3*y^2/4))/M t y := by
  have hr : (t*y)^2 ≤ 8*(t^2/2) := by linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have hq : t^2/2 ≤ 0.106 := by nlinarith
  have hn := numerator (by positivity) hq hr
  change _ ≤ _ * factor t y at hn
  have hl := paid ht hu hy
  have hm := paid ht hu (y:=-y) (by rwa [neg_sq])
  rw [show factor t (-y) = factor t y by simp [factor],show M t (-y) = M t y by simp [M],
    mul_neg] at hm
  have hb := coeff_pos t ht hu
  have hF : 0 < factor t y := by unfold factor; linarith [sq_nonneg (t*y)]
  have hz : (excess t y+excess t (-y))/2*M t y*t^2 ≤ coeff t*((t*y)^2+1.25*(t^2/2)^2) := by
    apply le_of_mul_le_mul_right _ hF
    linarith only [hl,hm,mul_le_mul_of_nonneg_left hn hb.le]
  rw [le_div_iff₀ (Pair.M_pos ht y)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^2)
  refine hz.trans ?_
  have hv := mul_le_mul_of_nonneg_left (show 0.9375*t^2/4 ≤ 0.062 by linarith only [hq])
    (sq_nonneg y)
  field_simp
  linarith only [hv]

#print axioms paired_central
end AppendixA
