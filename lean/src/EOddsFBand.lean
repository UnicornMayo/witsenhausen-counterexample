import EOddsKernel
import EFitHermite

/-! Uniform component bounds on the third-power Gaussian mixture.
Only the scaled center and the product of the two radii are used. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Set Fit.Pair
set_option maxHeartbeats 2900000

structure FBand (d₀ d₁ l h f g : ℝ) : Prop where
  pos : 5.8 ≤ d₀
  cap : d₁ ≤ 8.26
  absL : -d₀ ≤ l
  absH : h ≤ d₀
  gap : 2.2 ≤ d₀/2 + min 0 l / d₀
  second :
    let B := d₀/d₁
    let Y := d₀/2 + max 0 h/d₀
    ((d₀/2)^2-4*B^2)*Y+d₀/2+3*(max 0 h/d₀) ≤ 2*d₀*f
  third :
    let B := d₀/d₁
    let Y := d₀/2 + max 0 h/d₀
    ((d₀/2)^2-6*B^2)*Y^2+6*(max 0 h/d₀)*Y+3 ≤ 6*d₀*g

variable {d₀ d₁ l h f g d L σ x y B r s t : ℝ}

theorem low_pair (hx : 2.2 ≤ x) (hy : y ≤ 5.2) (hv : 7 ≤ x*y)
    (hb : B ∈ Icc (0:ℝ) 1) (hd : d=x+y) :
    0 ≤ F₂ d x B ∧ 0 ≤ F₃ d x B := by
  have h₁ : 0 ≤ (x*y-4)*x + B*(2*x-y) := by
    have hm := mul_nonneg (show 0 ≤ x*y-7 by linarith) (show 0 ≤ x by linarith)
    have ht := mul_nonneg hb.1 (show 0 ≤ 2*x-y+0.8 by linarith)
    linarith only [hx,hb.2,hm,ht]
  have h₂ : 0 ≤ (x*y-6)*x^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h₃ : 0 ≤ (x*y-3)*(x^2-3)-6 := by
    have h₀ : 1.84 ≤ x^2-3 := by nlinarith
    have hu := mul_le_mul (show 4 ≤ x*y-3 by linarith only [hv]) h₀ (by norm_num) (by linarith)
    linarith only [hu]
  unfold F₂ F₃
  rw [hd]
  constructor
  · linarith only [h₁]
  linarith only [mul_nonneg (sub_nonneg.mpr hb.2) h₂,mul_nonneg hb.1 h₃,
    mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]

theorem high_pair {b S H : ℝ} (hr : r ∈ Icc b 1) (hp : 0 < b)
    (hH : 2.9 ≤ H) (hs : 0 ≤ S) (hx : 0 ≤ x) (hb : B ∈ Icc (0:ℝ) 1)
    (hd : d=x+y) (he : r*(x+y)=2*H) (ht : r*(x-y) ≤ 2*S)
    (hv : r^2*(x*y) ≤ H^2) :
    r^3*(2*F₂ d x B) ≤ (H^2-4*b^2)*(H+S)+H+3*S ∧
    r^4*(6*F₃ d x B) ≤ (H^2-6*b^2)*(H+S)^2+6*S*(H+S)+3 := by
  have hq := hp.trans_le hr.1
  have h₀ : b^2 ≤ r^2 := pow_le_pow_left₀ hp.le hr.1 2
  have h₁ : r*x ≤ H+S := by linarith only [he,ht]
  have h₂ : r^2*B ≤ 1 := mul_le_one₀ (pow_le_one₀ hq.le hr.2) hb.1 hb.2
  have h₃ : 0 ≤ r^2*B := mul_nonneg (sq_nonneg _) hb.1
  have h₄ : b^2 ≤ 1 := h₀.trans (pow_le_one₀ hq.le hr.2)
  have h₅ : 0 ≤ H^2-6*b^2 := by nlinarith only [hH,h₄]
  have hu := mul_le_mul (show r^2*(x*y)-4*r^2 ≤ H^2-4*b^2 by linarith only [hv,h₀])
    h₁ (mul_nonneg hq.le hx) (by linarith only [h₅,sq_nonneg b])
  have hw := mul_le_mul (show r^2*(x*y)-6*r^2 ≤ H^2-6*b^2 by linarith only [hv,h₀])
    (pow_le_pow_left₀ (mul_nonneg hq.le hx) h₁ 2) (sq_nonneg _) h₅
  have hk := mul_le_mul_of_nonneg_left (show r*(2*x-y) ≤ H+3*S by linarith only [he,ht]) h₃
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul ht h₁ (mul_nonneg hq.le hx)
    (by linarith only [hs])) h₃
  have hl : r^4*(B*(2-B)) ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hq.le hr.2) (mul_nonneg hb.1 (by linarith only [hb.2]))
      (by nlinarith only [sq_nonneg (B-1)])
  unfold F₂ F₃
  rw [hd]
  constructor
  · linarith only [hu,hk,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H+3*S by linarith only [hs,hH])]
  have hH₀ : 0 ≤ H := by linarith only [hH]
  linarith only [hw,hm,hl,mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ S*(H+S) by positivity)]

#print axioms high_pair
end AppendixE.Odds.Arc
