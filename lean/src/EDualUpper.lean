import EDualPower
import EDualScore

/-! The four regions are joined by a smooth cubic correction. -/
noncomputable section
namespace AppendixE.Dual.Params
open Real AppendixA
set_option maxHeartbeats 5200000
set_option maxRecDepth 8800
variable {p : Params} {d L : ℝ}

structure Use (p : Params) (d L : ℝ) : Prop where
  lo : p.a ≤ d
  hi : d ≤ p.b
  pd : 5.8 ≤ d
  lower : d*(2.2-d/2) ≤ L
  edge : L ≤ d*(p.upper d-d/2)
  offset : 0 ≤ p.A
  multiple : 0 ≤ p.C
  width : 0 < p.τ
  inner : p.τ < p.upper d

theorem bound (ht : p.Tested) (h : p.Use d L) :
    Valid d L (p.price d) (p.poly d) (p.test d) (p.test' d) := by
  intro x
  change 0 ≤ p.main d x + H d L x*p.test d x - p.test' d x
  have hd : 0 ≤ d := by linarith [h.pd]
  have hp := h.offset
  have ha := h.width
  have hu := h.inner
  have hc := h.multiple
  have hn := score_base hd L x
  rcases _root_.le_total x 0 with hx|hx
  · have hw := ht.neg d (-x) h.lo h.hi (neg_nonneg.mpr hx) (by simp)
    simp only [f₀,neg_neg] at hw
    have hh := score_neg h.pd h.lower hx
    have hs := mul_le_mul_of_nonneg_right hh (pow_nonneg (neg_nonneg.mpr hx) 3)
    simp only [test,test',cube,dc,max_eq_right (show x-p.upper d ≤ 0 by linarith),
      max_eq_left (neg_nonneg.mpr hx)]
    linarith only [hw,hs,mul_le_mul_of_nonneg_right hn hp]
  rcases _root_.le_total x (p.upper d) with hv|hv
  · simp only [test,test',cube,dc,max_eq_right (sub_nonpos.mpr hv),
      max_eq_right (neg_nonpos.mpr hx)]
    rcases _root_.le_total x (p.upper d-p.τ) with hx'|hx'
    · have hz := sub_pos.mpr hu
      have hw := ht.left d (x/(p.upper d-p.τ)) h.lo h.hi (div_nonneg hx hz.le)
        (fun _ => (div_le_one hz).mpr hx')
      simp only [f₁,div_mul_cancel₀ _ hz.ne'] at hw
      linarith only [hw,mul_le_mul_of_nonneg_right hn hp]
    have hw := ht.right d ((p.upper d-x)/p.τ) h.lo h.hi (div_nonneg (sub_nonneg.mpr hv) ha.le)
      (fun _ => (div_le_one ha).mpr (by linarith))
    simp only [f₂,div_mul_cancel₀ _ ha.ne',sub_sub_cancel] at hw
    have he := score_tangent hd (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hv))
      (show d*(x-p.upper d) ≤ -(L-d*(x-d/2)) by linarith only [h.edge])
    have heq : d*d*((p.upper d-x)/p.τ)*p.τ=d*d*(p.upper d-x) := by field_simp
    rw [heq] at hw
    linarith only [hw,mul_le_mul_of_nonneg_right he hp]
  have hy := sub_nonneg.mpr hv
  have hw := ht.pos d (x-p.upper d) h.lo h.hi hy (by simp)
  simp only [f₃,add_sub_cancel] at hw
  have he := score_hi hd (mul_nonneg hd hy)
    (show d*(x-p.upper d) ≤ -(L-d*(x-d/2)) by linarith only [h.edge])
  have hz := bump_nn (mul_nonneg hd hy)
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)] at he
  simp only [test,test',cube,dc,max_eq_left hy,max_eq_right (neg_nonpos.mpr hx)]
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2+bump (d*(x-p.upper d)) by positivity)
  have ht' := mul_le_mul_of_nonneg_right he
    (show 0 ≤ p.A+p.C*(x-p.upper d)^3 by positivity)
  unfold bump at *
  linarith only [hw,ht']

#print axioms bound
end AppendixE.Dual.Params
