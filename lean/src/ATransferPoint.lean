import APoint
/-! Improved pointwise bound in the region y² ≤ 3. -/
noncomputable section
namespace AppendixA.Center
open Real
set_option maxHeartbeats 1800000

theorem shift_new {h q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.106) (hr : h^2 ≤ 6*q) :
    1 + 0.9*(h^2/2) - 0.26*q ≤ exp h - h*exp q := by
  have ht := exp_three h
  rcases le_total h 0 with hn|hn
  · linarith only [mul_le_mul_of_nonpos_left (Real.add_one_le_exp q) hn, ht,
      mul_le_mul_of_nonpos_left hr hn, hq,sq_nonneg h]
  have hc : 0 ≤ 0.106*(0.26 - 1.055*h)+h^3/6+0.05*h^2 := by
    linarith only [mul_nonneg (sq_nonneg (h-0.384)) (show 0 ≤ h+1.068 by linarith),
      hn,sq_nonneg h]
  linarith only [ht, mul_le_mul_of_nonneg_left (exp_small hq hu) hn, mul_nonneg hq hc,
    mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hn 3),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg h)]

theorem prod_new {l q W d b : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hu : q ≤ 0.106)
    (hw : 7 ≤ W) (hd : 0.95*W ≤ d) (hd' : d ≤ 1.3*W)
    (hb : 0 < b) (hb' : b ≤ 1.11)
    (hid : d = W+l-(b-1+q)) {r : ℝ} (hr : 1+0.9*l-0.26*q ≤ r) :
    (1+1.5*l-0.61*q)*d ≤ r*(r*(1+W)-exp q*b) := by
  have h₁ : W*(0.9*l-0.26*q)-0.1*l-0.432*q ≤ r*(1+W)-exp q*b-d := by
    linarith only [hid, mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1+W),
      mul_le_mul_of_nonneg_right (exp_small hq hu) hb.le, mul_le_mul_of_nonneg_left hb' hq, hq]
  have h₂ : (1+0.68*l-0.342*q)*d ≤ r*(1+W)-exp q*b := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hd hq,mul_le_mul_of_nonneg_left hd' hl,
      mul_le_mul_of_nonneg_right hw hl,mul_le_mul_of_nonneg_right hw hq,hl,hq]
  have hx := mul_nonneg (by linarith : 0 ≤ 1+0.68*l-0.342*q) (by linarith : 0 ≤ d)
  refine le_trans ?_ (mul_le_mul hr h₂ hx (by linarith))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [sq_nonneg q,sq_nonneg l,mul_le_mul_of_nonneg_left hu hl,hl,hq])
    (by linarith)

theorem num_new {h q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.106)
    (hr : h^2 ≤ 6*q) :
    ((exp h-exp q)^2+(exp (-h)-exp q)^2)/2 ≤
      (h^2+1.2*q^2)*(1+1.5*(h^2/2)-0.61*q) := by
  let l := h^2/2
  let c := cosh h-1
  have hc : 0 ≤ c := by exact sub_nonneg.mpr (Real.one_le_cosh _)
  have hl : 0 ≤ l := by unfold l; positivity
  have hl' : l ≤ 0.424 := by unfold l; linarith
  have hc' : c*(1-l/6) ≤ l := by
    unfold c l; linarith only [cosh_bound h]
  have h₁ : c ≤ 1.08*l := by linarith only [hc',mul_le_mul_of_nonneg_left hl' hc,hc]
  have h₂ : c*(c+1-q) ≤ l*(1+1.5*l-0.61*q) := by
    have h₃ : c+1-q ≤ (1-l/6)*(1+1.5*l-0.61*q) := by
      linarith only [h₁,mul_le_mul_of_nonneg_left hl' hl,hl,mul_nonneg hl hq,hq]
    linarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ 1+1.5*l-0.61*q by linarith),
      mul_le_mul_of_nonneg_left h₃ hc]
  have h₄ : (exp q-1)^2 ≤ 1.2*q^2*(1+1.5*l-0.61*q) := by
    have he := pow_le_pow_left₀ (show 0 ≤ exp q -1 by linarith [add_one_le_exp q])
      (exp_small hq hu) 2
    linarith only [he, mul_le_mul_of_nonneg_left hu (sq_nonneg q),
      mul_nonneg (sq_nonneg q) hl,sq_nonneg q]
  have hid : ((exp h-exp q)^2+(exp (-h)-exp q)^2)/2 =
      2*c*(c+2-exp q)+(exp q-1)^2 := by
    have hmul : exp h * exp (-h) = 1 := by rw [← Real.exp_add]; simp
    unfold c
    rw [Real.cosh_eq]
    linarith only [hmul]
  rw [hid,show h^2 = 2*l by unfold l; ring]
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left (add_one_le_exp q) hc]
end AppendixA.Center

namespace AppendixA
open Real
namespace Center
def factorNew (t y : ℝ) := 1+1.5*((t*y)^2/2)-0.61*(t^2/2)

theorem basicNew {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y^2 ≤ 3) :
    0 < denom mask (coeff t) t y ∧
    factorNew t y * (t^2*M t y) ≤ (exp (t^2/2)*baseD t y) *
      (exp (t^2/2)*denom mask (coeff t) t y*(1+exp (5-y^2))) := by
  have hq : t^2/2 ≤ 0.106 := by nlinarith
  have hx : (t*y)^2 ≤ 6*(t^2/2) := by nlinarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have hw : 7 ≤ exp (5-y^2) :=
    le_trans (by rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [Real.exp_one_gt_d9] : 7 ≤ exp 2) (exp_le_exp.mpr (by linarith))
  have hid : t^2*M t y = exp (5-y^2)+(t*y)^2/2-(coeff t-1+t^2/2) := by
    unfold M coeff
    field_simp
    ring
  have hd : 0.95*exp (5-y^2) ≤ t^2*M t y := by
    linarith only [hid,sq_nonneg (t*y), coeff_le t ht hu,hq,hw]
  have hd' : t^2*M t y ≤ 1.3*exp (5-y^2) := by
    linarith only [hid,coeff_pos t ht hu,hx,hq,hw]
  have he : exp (t^2/2)*baseD t y = exp (t*y)-t*y*exp (t^2/2) := by
    unfold baseD
    rw [mul_sub,← exp_add,show t^2/2 + (t*y - t^2/2) = t*y by ring, mul_comm (exp _)]
  have hf : exp (t^2/2)*denom mask (coeff t) t y*(1+exp (5-y^2)) =
      exp (t^2/2)*baseD t y*(1+exp (5-y^2))-exp (t^2/2)*coeff t := by
    unfold denom mask baseD
    field_simp
  have hl : 1+0.9*((t*y)^2/2)-0.26*(t^2/2) ≤ exp (t^2/2)*baseD t y := by
    rw [he]; exact shift_new (by positivity) hq hx
  have ha := prod_new (by positivity) (by positivity) hq hw hd hd'
    (coeff_pos t ht hu) (coeff_le t ht hu) hid hl
  rw [← hf] at ha
  exact ⟨(basic ht hu (by linarith : y^2 ≤ 4)).1,ha⟩

theorem paidNew {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y^2 ≤ 3) :
    excess t y * (factorNew t y * (t^2*M t y)) ≤
      coeff t * (exp (t*y)-exp (t^2/2))^2 := by

  have hd := basicNew ht hu hy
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

theorem central_new {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46)
    (hy : y^2 ≤ 3) :
    (excess t y+excess t (-y))/2*M t y*t^2 ≤ coeff t*((t*y)^2+1.2*(t^2/2)^2) := by
  have hr : (t*y)^2 ≤ 6*(t^2/2) := by linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have hq : t^2/2 ≤ 0.106 := by nlinarith
  have hn := num_new (by positivity) hq hr
  change _ ≤ _ * factorNew t y at hn
  have hl := paidNew ht hu hy
  have hm := paidNew ht hu (y:=-y) (by rwa [neg_sq])
  rw [show factorNew t (-y) = factorNew t y by simp [factorNew],show M t (-y) = M t y by simp [M],
    mul_neg] at hm
  have hb := coeff_pos t ht hu
  have hF : 0 < factorNew t y := by unfold factorNew; linarith [sq_nonneg (t*y)]
  have hz : (excess t y+excess t (-y))/2*M t y*t^2 ≤ coeff t*((t*y)^2+1.2*(t^2/2)^2) := by
    apply le_of_mul_le_mul_right _ hF
    linarith only [hl,hm,mul_le_mul_of_nonneg_left hn hb.le]
  exact hz
#print axioms central_new
end AppendixA
