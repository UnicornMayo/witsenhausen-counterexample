import EFitLine

/-! Convex interpolation of a weighted Gaussian integral against a
separately affine support. No sampling of interior points is used. -/
noncomputable section
namespace AppendixE.Fit.Gauge.Frame
open Real MeasureTheory Set Stop
set_option maxHeartbeats 3200000
set_option maxRecDepth 8800

variable (c : Frame ℝ)
def test (z r : ℝ) := (4/19)*h c.z₀ c.r₀^2 * (exp (c.θ z r)/(r+c.b) * V (u z r) (v z r))-c.M z r
def integrand (z r t : ℝ) := (1-t)*exp (c.E z r t-log (r+c.b))

theorem as_integral (z r : ℝ) (hr : 0 < r+c.b) :
    c.test z r = (4/19)*h c.z₀ c.r₀^2 * unit (c.integrand z r) - c.M z r := by
  have hi (t : ℝ) : c.integrand z r t = exp (c.θ z r)/(r+c.b) *
      ((1-t)*exp (-(u z r*t)-v z r*t^2)) := by
    unfold integrand E
    rw [exp_sub,exp_log hr,show c.θ z r-u z r*t-v z r*t^2=
      c.θ z r+(-(u z r*t)-v z r*t^2) by ring,exp_add]
    ring
  unfold test V unit;simp_rw [hi];rw [intervalIntegral.integral_const_mul]

theorem mix {x y z r s w a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hr : 0 < r+c.b) (hs : 0 < s+c.b)
    (hw : w+c.b=a*(r+c.b)+b*(s+c.b))
    (he : ∀ t ∈ Icc (0:ℝ) 1, c.E z w t ≤ a*c.E x r t+b*c.E y s t)
    (hm : c.M z w = a*c.M x r+b*c.M y s) :
    c.test z w ≤ a*c.test x r+b*c.test y s := by
  have hp : 0 < w+c.b := by
    rw [hw];rcases ha.eq_or_lt with h|h
    · subst a; rw [zero_add] at hab;rw [hab,zero_mul,zero_add,one_mul];exact hs
    exact add_pos_of_pos_of_nonneg (mul_pos h hr) (mul_nonneg hb hs.le)
  have hc (z r : ℝ) : Continuous (c.integrand z r) := by unfold integrand E;fun_prop
  have hu : unit (c.integrand z w) ≤ a*unit (c.integrand x r)+b*unit (c.integrand y s) := by
    rw [←u_linear (hc _ _) (hc _ _)]
    apply u_mono (hc _ _) ((continuous_const.mul (hc _ _)).add (continuous_const.mul (hc _ _)))
    intro t ht
    have hl := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hr) (mem_Ioi.mpr hs) ha hb hab
    have hh := convexOn_exp.2 (mem_univ (c.E x r t-log (r+c.b)))
      (mem_univ (c.E y s t-log (s+c.b))) ha hb hab
    simp only [smul_eq_mul,←hw] at hl hh
    have hd : c.E z w t-log (w+c.b) ≤ a*(c.E x r t-log (r+c.b))+b*(c.E y s t-log (s+c.b)) := by
      linarith only [he t ht,hl]
    unfold integrand; simp only [Pi.add_apply, Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd).trans hh) (sub_nonneg.mpr ht.2)]
  rw [c.as_integral _ _ hp,c.as_integral _ _ hr,c.as_integral _ _ hs,hm]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (4/19)*h c.z₀ c.r₀^2 by positivity)]

theorem b_pos : 0 < c.b := by unfold b;split <;> norm_num

theorem z_test {r : ℝ} (hr : r ∈ Icc 2.16 4.81) :
    ConvexOn ℝ (Icc (7.30:ℝ) 17) (fun z => c.test z r) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hu
  simp only [smul_eq_mul]
  have hr' : 0 < r+c.b := by linarith only [hr.1,c.b_pos]
  apply c.mix ha hb hu hr' hr'
  · rw [←add_mul,hu,one_mul]
  · intro t ht
    exact (c.convex_z hr ht).2 (mem_univ x) (mem_univ y) ha hb hu
  unfold M A u₁ u₂;rw [show a=1-b by linarith only [hu]];ring

theorem r_test {z : ℝ} (hz : z ∈ Icc 7.30 17) :
    ConvexOn ℝ (Icc (2.16:ℝ) 4.81) (fun r => c.test z r) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hu
  simp only [smul_eq_mul]
  apply c.mix ha hb hu (by linarith only [c.b_pos,hx.1]) (by linarith only [c.b_pos,hy.1])
  · rw [show a=1-b by linarith only [hu]];ring
  · intro t ht
    exact (c.convex_r hz ht).2 (mem_univ x) (mem_univ y) ha hb hu
  unfold M A u₁ u₂;rw [show a=1-b by linarith only [hu]];ring

theorem corners {x y z r s w : ℝ} (hx : x ∈ Icc 7.30 17) (hy : y ∈ Icc 7.30 17)
    (hr : r ∈ Icc 2.16 4.81) (hs : s ∈ Icc 2.16 4.81)
    (h₀ : c.test x r ≤ 0) (h₁ : c.test x s ≤ 0)
    (h₂ : c.test y r ≤ 0) (h₃ : c.test y s ≤ 0)
    (hz : z ∈ Icc x y) (hw : w ∈ Icc r s) : c.test z w ≤ 0 := by
  have hw' : w ∈ Icc 2.16 4.81 := ⟨hr.1.trans hw.1,hw.2.trans hs.2⟩
  refine ((c.z_test hw').le_max_of_mem_Icc hx hy hz).trans (max_le ?_ ?_)
  · exact ((c.r_test hx).le_max_of_mem_Icc hr hs hw).trans (max_le h₀ h₁)
  exact ((c.r_test hy).le_max_of_mem_Icc hr hs hw).trans (max_le h₂ h₃)

#print axioms corners
end AppendixE.Fit.Gauge.Frame
