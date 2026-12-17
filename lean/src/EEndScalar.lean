import EEndDebit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A signed Gaussian debit uses an upper bound on a triangular
Laplace transform. The proof here holds for every real exponent below 3. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set
set_option maxHeartbeats 1200000

theorem minimum {f f' : ℝ → ℝ} (d : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t*f' t) (x : ℝ) : f 0 ≤ f x := by
  rcases le_total 0 x with hx|hx
  · have hm : MonotoneOn f (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y _ => (d y).continuousAt.continuousWithinAt
      · exact fun y _ => (d y).differentiableAt.differentiableWithinAt
      intro y hy
      rw [interior_Icc] at hy
      rw [(d y).deriv]
      exact nonneg_of_mul_nonneg_right (h y) hy.1
    exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hm : AntitoneOn f (Icc x 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y _ => (d y).continuousAt.continuousWithinAt
    · exact fun y _ => (d y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [interior_Icc] at hy
    rw [(d y).deriv]
    exact nonpos_of_mul_nonneg_right (h y) hy.2
  exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

theorem exp_debit (u : ℝ) : (3-u)*exp u ≤ 3+2*u+u^2/2 := by
  let f (t : ℝ) := 3+2*t+t^2/2-(3-t)*exp t
  let p (t : ℝ) := 2+t-(2-t)*exp t
  let q (t : ℝ) := 1-(1-t)*exp t
  have df (t : ℝ) : HasDerivAt f (p t) t := by
    have h := hasDerivAt_id' t
    refine ((((h.const_mul 2).const_add 3).add ((h.pow 2).div_const 2)).sub
      ((h.const_sub 3).mul (Real.hasDerivAt_exp t))).congr_deriv ?_
    unfold p;ring
  have dp (t : ℝ) : HasDerivAt p (q t) t := by
    have h := hasDerivAt_id' t
    refine ((h.const_add 2).sub ((h.const_sub 2).mul (Real.hasDerivAt_exp t))).congr_deriv ?_
    unfold q;ring
  have dq (t : ℝ) : HasDerivAt q (t*exp t) t := by
    have h := hasDerivAt_id' t
    refine (((h.const_sub 1).mul (Real.hasDerivAt_exp t)).const_sub 1).congr_deriv ?_
    ring
  have hq (t : ℝ) : 0 ≤ q t := by
    have hm := minimum (f':=fun s => s*exp s) dq
      (fun s => by rw [←mul_assoc,←sq];positivity) t
    exact (show 0 = q 0 by simp [q]).le.trans hm
  have hp : Monotone p := monotone_of_deriv_nonneg
    (fun t => (dp t).differentiableAt) (fun t => by rw [(dp t).deriv]; exact hq t)
  have hs (t : ℝ) : 0 ≤ t*p t := by
    have hz : p 0 = 0 := by simp [p]
    rcases le_total t 0 with ht|ht
    · exact mul_nonneg_of_nonpos_of_nonpos ht ((hp ht).trans_eq hz)
    exact mul_nonneg ht (hz.symm.le.trans (hp ht))
  have hh := minimum df hs u
  rw [show f 0 = 0 by simp [f]] at hh
  exact sub_nonneg.mp hh

def triangle (u : ℝ) := ∫ t in (0:ℝ)..1, (1-t)*exp (t*u)

theorem triangle_eq (u : ℝ) : u^2*triangle u = exp u-1-u := by
  let F (t : ℝ) := (1+u-t*u)*exp (t*u)
  have d (t : ℝ) : HasDerivAt F (u^2*((1-t)*exp (t*u))) t := by
    have h := (hasDerivAt_id' t).mul_const u
    exact ((h.const_sub (1+u)).mul h.exp).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => d t)
    ((show Continuous (fun t => u^2*((1-t)*exp (t*u))) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  unfold triangle
  rw [h]
  unfold F
  rw [zero_mul,exp_zero]
  ring

theorem triangle_bound {u : ℝ} (hu : u < 3) : triangle u ≤ 3/(2*(3-u)) := by
  by_cases hz : u = 0
  · subst u
    unfold triangle
    simp only [mul_zero,exp_zero,mul_one]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,
      integral_id,smul_eq_mul]
    norm_num
  rw [le_div_iff₀ (by linarith : 0 < 2*(3-u))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
  linarith only [exp_debit u,triangle_eq u,congrArg (fun x => u*x) (triangle_eq u)]

#print axioms triangle_bound
end AppendixE.End
