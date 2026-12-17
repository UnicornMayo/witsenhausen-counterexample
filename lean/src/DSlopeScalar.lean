import Slope
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace AppendixD.Speed
open Real
set_option maxHeartbeats 1800000
/-- The diameter and curvature inequalities give the first slope bound. -/
theorem coarse {p n : ℝ}
    (hdiam : 4*(n+n^2) ≤ ((219/25)*min p 0.133)^2)
    (hcurv : p*(2.048 - 3/8 - 4*n) ≤ 2/25) :
    p < 3/50 := by
  by_contra! hp
  let r := min p 0.133
  have hl : 3/50 ≤ r := le_min hp (by norm_num)
  have hu : r ≤ 0.133 := min_le_right _ _
  have hr : 0 ≤ r := by linarith
  have he : r*(2.048-3/8-4*n) ≤ 2/25 := by
    rcases le_total (2.048-3/8-4*n) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr h).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h).trans hcurv
  -- Bound 4n by 11r − .392 on this interval by squaring at the endpoints.
  have box := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  let z := 11*r-0.392
  have bnd : 4*n ≤ z := by
    have hz : 0 ≤ z := by unfold z; linarith
    have hq : 4*((219/25)*r)^2 ≤ z*(z+4) := by
      unfold z
      linarith
    change 4*(n+n^2) ≤ ((219/25)*r)^2 at hdiam
    by_contra! bad
    linarith [mul_pos (sub_pos.mpr bad) (show 0 < 4*n+z+4 by linarith)]
  have hh := mul_le_mul_of_nonneg_left bnd hr
  unfold z at hh
  linarith

/-- Concavity of a cubic with nonpositive leading coefficients
    on a nonnegative interval, in a form that preserves strictness. -/
theorem chord (c d : ℝ) {b l r x : ℝ} (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hlt : l < r) (hx : l ≤ x) (hy : x ≤ r)
    (h0 : 0 < c + d*l - b*l^2 - 32*l^3)
    (h1 : 0 < c + d*r - b*r^2 - 32*r^3) :
    0 < c + d*x - b*x^2 - 32*x^3 := by
  have h2 : 0 < (r-x)*(c + d*l - b*l^2 - 32*l^3) +
                (x-l)*(c + d*r - b*r^2 - 32*r^3) := by
    rcases hy.eq_or_lt with he|he
    · rw [he]
      linarith [mul_pos (sub_pos.mpr hlt) h1]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) h0)
        (mul_nonneg (sub_nonneg.mpr hx) h1.le)
  have h3 := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    (show 0 ≤ b+32*(x+l+r) by linarith)
  have h4 := mul_nonneg (sub_nonneg.mpr hlt.le) h3
  exact pos_of_mul_pos_right
    (show 0 < (r-l)*(c + d*x - b*x^2 - 32*x^3) by linarith)
    (sub_nonneg.mpr hlt.le)

/-- The second comparison on the remaining triangle. -/
theorem fine {P p : ℝ} (hl : 0 ≤ P) (hu : P ≤ 17/100)
    (hp : p ≤ 3/50) (hk : p*(2.048 - p - 32*p^2 - 5/4*P) ≤ 2/25) :
    p < 0.041+0.033*P := by
  by_contra! hh
  have lp : 0.041 ≤ p := by linarith
  rcases le_total p (0.04661) with h|h
  · have hc := chord (-2/25) (2.048+5/4*0.041/0.033) (b:=1+5/4/0.033) (by norm_num)
      (by norm_num) (by norm_num) lp h (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ p by linarith)]
  · have hc := chord (-2/25) (2.048-5/4*0.17) (b:=1) (by norm_num)
      (by norm_num) (by norm_num) h hp (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ p by linarith)]

theorem scale {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 8.76*0.06) :
    4*5.81*exp (w^2) < 32 := by
  have h : w^2 ≤ 0.28 := by nlinarith
  have he := exp_bound' (sq_nonneg w) (show w^2 ≤ 1 by linarith) (n:=2) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he,h,pow_le_pow_left₀ (sq_nonneg w) h 2]

#print axioms coarse
#print axioms fine
#print axioms scale
end AppendixD.Speed
