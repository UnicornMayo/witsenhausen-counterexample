import AExp
import Mathlib.Tactic.Positivity
/-! A sign certificate for the second and third heat coefficients.
The antiderivative comparison uses cubic polynomials on each of
the two exterior intervals. -/
noncomputable section
namespace AppendixE.End.Heat
set_option maxHeartbeats 2200000

def p₂ (d x : ℝ) := (d-x)*x^2 - x - d
def p₃ (d x : ℝ) := (d-x)*x^3 - 3*d*x + 3

def Q (A B C x : ℝ) := x*(A+B*x+C*x^2)
def Q' (A B C x : ℝ) := A+2*B*x+3*C*x^2
def cert (d A B C x : ℝ) := Q' A B C x - (x+d/2-2.65)*Q A B C x

structure Valid (d : ℝ) (p : ℝ → ℝ) (A B C D E F : ℝ) : Prop where
  left (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q A B C x ∧ cert d A B C x ≤ p (2.65-x)
  middle (x : ℝ) (hl : 2.65 ≤ x) (hr : x ≤ d-2.65) : 0 ≤ p x
  right (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q D E F x ∧ cert d D E F x ≤ p (d-2.65+x)

variable {d : ℝ}

private theorem middle (hd : 6.48 ≤ d) {x : ℝ} (hl : 2.65 ≤ x) (hr : x ≤ d-2.65) :
    0 ≤ p₂ d x ∧ 0 ≤ p₃ d x := by
  have h : 1.54*d ≤ (d-x)*x := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),hd]
  have hp : 0 < d := by linarith
  have hx : 0 < x := by linarith
  unfold p₂ p₃
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h hx.le,
      mul_le_mul_of_nonneg_left hl hp.le,hr,hp]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),
    mul_le_mul_of_nonneg_left hl (mul_pos hp hx).le,mul_pos hp hx]

theorem two (hd : 6.48 ≤ d) (hu : d ≤ 10) : Valid d (p₂ d) 12 (-3) 1 12 4 0 := by
  have hs := sub_nonneg.mpr hd
  let H := d-6.48
  have hm : 0 ≤ H := hs
  have hb : H ≤ 3.52 := by unfold H; linarith
  constructor
  · intro x hx
    refine ⟨mul_nonneg hx (by nlinarith [sq_nonneg (x-1.5)]),?_⟩
    have h0 : 0 ≤ x^4-1.41*x^3+5.76*x^2 := by
      linarith only [sq_nonneg (x^2-0.705*x),sq_nonneg x]
    have h1 : 0 ≤ 6.0225+0.7*x-0.5*x^2+0.5*x^3 := by
      linarith only [hx,mul_nonneg hx (sq_nonneg (x-0.5))]
    have h2 := mul_nonneg hm h1
    unfold cert Q' Q p₂
    unfold H at h2
    linarith only [h0,h2,hx]
  · exact fun _ hl hr => (middle hd hl hr).1
  intro x hx
  refine ⟨mul_nonneg hx (by positivity),?_⟩
  have h1 : 0 ≤ 3.7101+3.64*H-H^2 := by nlinarith
  have h2 := mul_nonneg h1 hx
  unfold H at h2
  unfold cert Q' Q p₂
  linarith only [h2,hs,sq_nonneg (d-6.48),sq_nonneg x,pow_nonneg hx 3]

theorem three (hd : 6.48 ≤ d) (hu : d ≤ 10) : Valid d (p₃ d) 20 (-14) 3 27 20 2 := by
  let H := d-6.48
  have hm : 0 ≤ H := sub_nonneg.mpr hd
  have hb : H ≤ 3.52 := by unfold H; linarith
  constructor
  · intro x hx
    refine ⟨mul_nonneg hx (by nlinarith [sq_nonneg (x-7/3)]),?_⟩
    have h0 : 0 ≤ 2.75886375-2.8389*x+12.121*x^2-8.11*x^3+2*x^4 := by
      linarith only [sq_nonneg (x^2-2.0275*x),sq_nonneg (x-0.4),sq_nonneg x,hx]
    have h1 : 0 ≤ 10.659625-8.0675*x+0.95*x^2+0.5*x^3 := by
      linarith only [mul_nonneg (by linarith : 0 ≤ x+3.6) (sq_nonneg (x-1.8)),
        sq_nonneg (x-1.8),hx]
    have h2 := mul_nonneg hm h1
    unfold cert Q' Q p₃
    unfold H at h2
    linarith only [h0,h2]
  · exact fun _ hl hr => (middle hd hl hr).2
  intro x hx
  refine ⟨mul_nonneg hx (by positivity),?_⟩
  suffices 0 ≤ (50.42680055 + 85.687755*H+27.4485*H^2+2.65*H^3) +
      (16.925868+27.3903*H-3.54*H^2-H^3)*x +
      (19.2418-5.03*H-3*H^2)*x^2 + (12.34-2*H)*x^3+x^4 by
    unfold H at this
    unfold cert Q' Q p₃
    linarith only [this]
  have h1 : 0 ≤ 16.925868+27.3903*H-3.54*H^2-H^3 := by
    linarith only [hm,mul_le_mul_of_nonneg_right hb hm,
      mul_le_mul_of_nonneg_right hb (sq_nonneg H)]
  have h2 : -(10.2*H) ≤ 19.2418-5.03*H-3*H^2 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hb hm]
  have h3 : 0 ≤ 12.34-2*H := by linarith
  linarith only [mul_nonneg h1 hx,mul_le_mul_of_nonneg_right h2 (sq_nonneg x),
    mul_nonneg h3 (pow_nonneg hx 3),sq_nonneg (x^2-5.1*H),hm,sq_nonneg H,pow_nonneg hm 3]

theorem upper_three (hd : 6.48 ≤ d) (x : ℝ) : p₃ d x ≤ d^4/9 := by
  have hp : 0 < d := by linarith
  have h4 : (6.48:ℝ)^4 ≤ d^4 := pow_le_pow_left₀ (by norm_num) hd 4
  unfold p₃
  rcases le_total 0 x with hx|hx
  · have hc : (d-x)*x^3 ≤ 27*d^4/256 := by
      linarith only [mul_nonneg (sq_nonneg (x-3*d/4))
        (add_nonneg (sq_nonneg (x+d/4)) (div_nonneg (sq_nonneg d) (by norm_num : (0:ℝ) ≤ 8)))]
    linarith only [hc,h4,mul_nonneg hp.le hx]
  have hg : 6.48^3*d ≤ d^4 := by
    simpa only [← pow_succ] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hd 3) hp.le
  linarith only [hg,hd,pow_nonneg (neg_nonneg.mpr hx) 4,
    mul_nonneg hp.le (mul_nonneg (sq_nonneg (x+1)) (show 0 ≤ 2-x by linarith))]

#print axioms two
#print axioms three
#print axioms upper_three
end AppendixE.End.Heat
