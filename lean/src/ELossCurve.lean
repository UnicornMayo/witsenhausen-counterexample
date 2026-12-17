import AElement
import Mathlib.Analysis.Real.Pi.Bounds

/-! The endpoint principle in the curvature estimate of Section E.6.
The constant comparison A² ≤ 36BD works simultaneously at all odds. -/
noncomputable section
namespace AppendixE.Loss
open Real Set
set_option maxHeartbeats 2000000

def bell (a t : ℝ) := exp (-((a+t)^2)/2)
def slope (a t : ℝ) := -(a+t)*bell a t
def bend (a t : ℝ) := ((a+t)^2-1)*bell a t

theorem bell_slope (a t : ℝ) : HasDerivAt (bell a) (slope a t) t := by
  have h := (((hasDerivAt_id' t).const_add a).pow 2).neg.div_const 2
  exact
    h.exp.congr_deriv (show _ = -(a+t)*bell a t by
      unfold bell; simp only [Pi.pow_apply,Pi.neg_apply]; ring)

theorem slope_bend (a t : ℝ) : HasDerivAt (slope a) (bend a t) t := by
  apply (((hasDerivAt_id' t).const_add a).neg.mul (bell_slope a t)).congr_deriv
  simp only [slope,bend,Pi.neg_apply]
  ring

def curve (f : ℝ → ℝ → ℝ) (d A B C t : ℝ) :=
  A*exp (-(d^2)/8)*f 0 t+B*f (d/2) t+C*f (-d/2) t

theorem derive {f g : ℝ → ℝ → ℝ} (h : ∀ a t, HasDerivAt (f a) (g a t) t)
    (d A B C t : ℝ) : HasDerivAt (curve f d A B C) (curve g d A B C t) t :=
  (((h 0 t).const_mul _).add ((h (d/2) t).const_mul _)).add
    ((h (-d/2) t).const_mul _)

variable {d A B C a b t x : ℝ}

theorem convex_bound (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hu : A^2 ≤ 36*B*C)
    (h1 : 2 ≤ d/2+t) (h2 : 2 ≤ d/2-t) : 0 ≤ curve bend d A B C t := by
  have hp : 0 < bell (d/2) t := exp_pos _
  have hq : 0 < bell (-d/2) t := exp_pos _
  have hr : 0 < bell 0 t := exp_pos _
  have he : (exp (-(d^2)/8)*bell 0 t)^2 = bell (d/2) t * bell (-d/2) t := by
    unfold bell
    rw [sq,← exp_add,← exp_add,← exp_add]
    congr 1;ring
  have hi : (A*(exp (-(d^2)/8)*bell 0 t))^2 ≤
      36*(B*bell (d/2) t)*(C*bell (-d/2) t) := by
    rw [mul_pow,he]
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos hp hq).le]
  have hj : A*(exp (-(d^2)/8)*bell 0 t) ≤ 3*(B*bell (d/2) t+C*bell (-d/2) t) := by
    nlinarith only [hi,sq_nonneg (B*bell (d/2) t-C*bell (-d/2) t),
      add_nonneg (mul_nonneg hb hp.le) (mul_nonneg hc hq.le)]
  have hu1 : 0 ≤ (d/2+t)^2-4 := by nlinarith only [h1]
  have hu2 : 0 ≤ (-d/2+t)^2-4 := by nlinarith only [h2]
  unfold curve bend
  linarith only [hj,mul_nonneg hu1 (mul_nonneg hb hp.le),
    mul_nonneg hu2 (mul_nonneg hc hq.le),
    mul_nonneg (sq_nonneg (0+t)) (mul_nonneg ha (mul_pos (exp_pos (-(d^2)/8)) hr).le)]

def scaled (d A B C x : ℝ) := 0.31333*d*curve bell d A B C (x/d)
def raw (d A B C x : ℝ) :=
  (π*d/4)*AppendixA.phi (d/2)*exp (-x^2/(2*d^2))*(A+B*exp (-x/2)+C*exp (x/2))

theorem identity (hd : 0 < d) (A B C x : ℝ) :
    raw d A B C x = (π/√(2*π)/4)*d*curve bell d A B C (x/d) := by
  have h₁ : bell (d/2) (x/d) = exp (-(d^2)/8) * exp (-x^2/(2*d^2))*exp (-x/2) := by
    unfold bell
    rw [← exp_add,← exp_add]
    congr 1;field_simp;ring
  have h₂ : bell (-d/2) (x/d) = exp (-(d^2)/8) * exp (-x^2/(2*d^2))*exp (x/2) := by
    unfold bell
    rw [← exp_add,← exp_add]
    congr 1;field_simp;ring
  have h₃ : bell 0 (x/d) = exp (-x^2/(2*d^2)) := by
    unfold bell
    congr 1;ring
  unfold raw AppendixA.phi curve
  rw [h₁,h₂,h₃,show -((d/2)^2)/2= -(d^2)/8 by ring]
  ring

theorem endpoint (hd : 0 < d) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : A^2 ≤ 36*B*C) (h1 : 2 ≤ d/2+a/d) (h2 : 2 ≤ d/2-b/d)
    (hx : x ∈ Icc a b) {v : ℝ} (hl : scaled d A B C a ≤ v) (hr : scaled d A B C b ≤ v) :
    raw d A B C x ≤ v := by
  have hpi : π/√(2*π)/4 ≤ 0.31333 := by
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    have he := Real.sq_sqrt (by positivity : 0 ≤ 2*π)
    nlinarith only [he,pi_pos, Real.sqrt_nonneg (2*π),mul_lt_mul_of_pos_right pi_lt_d6 pi_pos]
  have hm : x/d ∈ Icc (a/d) (b/d) :=
    ⟨div_le_div_of_nonneg_right hx.1 hd.le,div_le_div_of_nonneg_right hx.2 hd.le⟩
  have hconv : ConvexOn ℝ (Icc (a/d) (b/d)) (curve bell d A B C) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f':=curve slope d A B C) (f'':=curve bend d A B C)
    · exact fun t _ => (derive bell_slope d A B C t).continuousAt.continuousWithinAt
    · exact fun t _ => (derive bell_slope d A B C t).hasDerivWithinAt
    · exact fun t _ => (derive slope_bend d A B C t).hasDerivWithinAt
    intro t ht
    have he := interior_subset ht
    exact convex_bound ha hb hc hu (by linarith only [h1,he.1]) (by linarith only [h2,he.2])
  have hab := hm.1.trans hm.2
  have hm' := hconv.le_on_segment (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (by rw [segment_eq_Icc hab];exact hm : x/d ∈ segment ℝ (a/d) (b/d))
  rw [identity hd]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hd.le)
    (show 0 ≤ curve bell d A B C (x/d) by unfold curve bell;positivity))
  rcases le_total (curve bell d A B C (a/d)) (curve bell d A B C (b/d)) with hh|hh
  · rw [max_eq_right hh] at hm'
    exact (mul_le_mul_of_nonneg_left hm' (by positivity)).trans hr
  rw [max_eq_left hh] at hm'
  exact (mul_le_mul_of_nonneg_left hm' (by positivity)).trans hl

#print axioms endpoint
end AppendixE.Loss
