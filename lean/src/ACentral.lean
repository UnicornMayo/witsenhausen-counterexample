import AElement

noncomputable section
namespace AppendixA.Center
open Real
set_option maxHeartbeats 1200000

/-- Central lower bound after rescaling both likelihoods by exp(q). -/
theorem shifted_lower {h q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.106)
    (hr : h^2 ≤ 8*q) :
    1 + h^2/2 - q/3 ≤ exp h - h*exp q := by
  have he := exp_small hq hu
  have hl := Real.add_one_le_exp q
  have hh : -1 ≤ h := by nlinarith
  have ht := exp_three h
  rcases le_total h 0 with hn|hn
  · linarith only [mul_le_mul_of_nonpos_left hl hn, ht,
      mul_le_mul_of_nonpos_left hr hn, mul_nonneg (show 0 ≤ 1+h by linarith) hq]
  · have hc : 0 ≤ 0.636*(1/3 - 1.055*h)+h^3 := by
      linarith only [mul_nonneg (sq_nonneg (h-0.473)) (show 0 ≤ h+0.946 by linarith),hn]
    linarith only [ht, mul_le_mul_of_nonneg_left he hn, mul_nonneg hq hc,
      mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hn 3)]

theorem prod_lower {l q W d b : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hu : q ≤ 0.106)
    (hw : 2.7 ≤ W) (hd : 0.9*W ≤ d) (hd' : d ≤ 1.5*W)
    (hb : 0 < b) (hb' : b ≤ 1.11)
    (hid : d = W+l-(b-1+q)) {r : ℝ} (hr : 1+l-q/3 ≤ r) :
    0 < r*(1+W)-exp q*b ∧
    (1+1.5*l-q)*d ≤ r*(r*(1+W)-exp q*b) := by
  have h := exp_small hq hu
  have h₁ : W*(l-q/3)-0.51*q ≤ r*(1+W)-exp q*b-d := by
    linarith only [hid, mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1+W),
      mul_le_mul_of_nonneg_right h hb.le, mul_le_mul_of_nonneg_left hb' hq, hq]
  have h₂ : (1+2*(l-q)/3)*d ≤ r*(1+W)-exp q*b := by
    rcases le_total l q with hlq|hlq
    · linarith only [h₁,mul_le_mul_of_nonpos_left hd (sub_nonpos.mpr hlq),
        mul_le_mul_of_nonneg_right hw hl,mul_le_mul_of_nonneg_right hw hq,hl,hq]
    · linarith only [h₁,mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hlq),
        mul_le_mul_of_nonneg_right hw hq,hq]
  have hp := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1+2*(l-q)/3)
    (by linarith : 0 < d)) h₂
  have hx := mul_nonneg (by linarith : 0 ≤ 1+2*(l-q)/3) (by linarith : 0 ≤ d)
  refine ⟨hp,le_trans ?_ (mul_le_mul hr h₂ hx (by linarith))⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [sq_nonneg q,sq_nonneg l,mul_le_mul_of_nonneg_left hu hl,hl])
    (by linarith)

theorem numerator {h q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.106)
    (hr : h^2 ≤ 8*q) :
    ((exp h-exp q)^2+(exp (-h)-exp q)^2)/2 ≤
      (h^2+1.25*q^2)*(1+1.5*(h^2/2)-q) := by
  let l := h^2/2
  let c := cosh h-1
  have hc : 0 ≤ c := by exact sub_nonneg.mpr (Real.one_le_cosh _)
  have hl : 0 ≤ l := by unfold l; positivity
  have hl' : l ≤ 0.424 := by unfold l; linarith
  have hc' : c*(1-l/6) ≤ l := by
    unfold c l; linarith only [cosh_bound h]
  have h₁ : c ≤ 1.08*l := by linarith only [hc',mul_le_mul_of_nonneg_left hl' hc,hc]
  have h₂ : c*(c+1-q) ≤ l*(1+1.5*l-q) := by
    have h₃ : c+1-q ≤ (1-l/6)*(1+1.5*l-q) := by
      linarith only [h₁,mul_le_mul_of_nonneg_left hl' hl,hl,mul_nonneg hl hq]
    linarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ 1+1.5*l-q by linarith),
      mul_le_mul_of_nonneg_left h₃ hc]
  have h₄ : (exp q-1)^2 ≤ 1.25*q^2*(1+1.5*l-q) := by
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
