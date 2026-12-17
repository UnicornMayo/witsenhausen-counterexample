import AElement
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Elementary exponential and logarithmic enclosures for the last scalar estimate.
Only cubic Taylor lower bounds and convexity are used. -/
noncomputable section
namespace AppendixA.Finish
open Real Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def trial (x : ℝ) := 1+(-x/32)+(-x/32)^2/2+(-x/32)^3/6

lemma exp_upper {x r : ℝ} (hr : 0 < r) (hy : 0 ≤ trial x)
    (hs : 1 ≤ r*(trial x)^32) : exp x ≤ r := by
  have he : trial x ≤ exp (-x/32) := exp_three _
  have hv := pow_le_pow_left₀ hy he 32
  rw [← exp_nat_mul,show (↑(32:ℕ):ℝ)*(-x/32) = -x by norm_num; ring,exp_neg] at hv
  have hb := hs.trans (mul_le_mul_of_nonneg_left hv hr.le)
  rwa [← div_eq_mul_inv, le_div_iff₀ (exp_pos _),one_mul] at hb

lemma log_u : log 0.0736 ≤ -2.609 := by
  rw [le_neg,← log_inv,le_log_iff_exp_le (by norm_num)]
  apply exp_upper <;> norm_num [trial]

lemma log_v : log 0.09 ≤ -2.407 := by
  rw [le_neg,← log_inv,le_log_iff_exp_le (by norm_num)]
  apply exp_upper <;> norm_num [trial]

lemma log_w : log 0.16 ≤ -1.83 := by
  rw [le_neg,← log_inv,le_log_iff_exp_le (by norm_num)]
  apply exp_upper <;> norm_num [trial]

lemma log_hi : -0.78 ≤ log 0.46 := by
  rw [le_log_iff_exp_le (by norm_num)]
  apply exp_upper <;> norm_num [trial]

lemma exp_lo : exp (-0.2) ≤ 0.819 := by apply exp_upper <;> norm_num [trial]
lemma exp_mid : exp 0.28 ≤ 1.324 := by apply exp_upper <;> norm_num [trial]
lemma exp_hi : exp 1.18 ≤ 3.26 := by apply exp_upper <;> norm_num [trial]

lemma chord {a b t x y : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : exp a ≤ x) (hb : exp b ≤ y) :
    exp ((1-t)*a+t*b) ≤ (1-t)*x+t*y := by
  have h := convexOn_exp.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr hu) ht (by ring)
  simp only [smul_eq_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hb ht))

lemma log_upper {t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : log u ≤ v) :
    log t ≤ v+t/u-1 := by
  have h := log_le_sub_one_of_pos (div_pos ht hu)
  rw [log_div ht.ne' hu.ne'] at h
  linarith

lemma root_exp {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (ha : 0.1 ≤ 1.5*t) :
    exp (3*t-0.2) ≤ 14.5*t-2.6-log t := by
  rcases le_total t 0.16 with h|h
  · have he := chord (t:=(100*t/16)) (by positivity) (by linarith) exp_lo exp_mid
    rw [show (1-(100*t/16))*(-0.2)+(100*t/16)*0.28 = 3*t-0.2 by ring] at he
    have hl := log_upper ht (by norm_num) log_v
    ring_nf at hl
    linarith only [ha,he,hl]
  · have he := chord (t:=(10*(t-0.16)/3)) (by linarith) (by linarith) exp_mid exp_hi
    rw [show (1-(10*(t-0.16)/3))*0.28+(10*(t-0.16)/3)*1.18 = 3*t-0.2 by ring] at he
    have hl := log_upper ht (by norm_num) log_w
    ring_nf at hl
    linarith only [h,he,hl]

lemma root_lower {t r w : ℝ} (ht : 0 < t) (hu : t ≤ 0.46)
    (hr : r = 2.5-log t) (hw : exp (2*w) = 1+(r-(6.2-16*t))-w) (hw0 : 0 ≤ w) :
    r-w ≤ 2.6-log t-1.5*t := by
  by_contra! h
  have hh : 2*w < 3*t-0.2 := by linarith
  have ha := root_exp ht hu (by linarith)
  linarith only [hr,h,hw,ha,exp_lt_exp.mpr hh]

#print axioms root_lower
end AppendixA.Finish
