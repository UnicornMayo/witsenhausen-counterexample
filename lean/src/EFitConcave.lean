import EFitShape

noncomputable section
namespace AppendixE.Fit.Scalar
open Real Set Pair
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400

def p (x y t B : ℝ) :=
  (y-(2-B)*t)*exp (x*t-B*t^2/2)+B^2*t^3/2
def dp (x y t B : ℝ) :=
  (t-(y-(2-B)*t)*t^2/2)*exp (x*t-B*t^2/2)+B*t^3
def d2p (x y t B : ℝ) :=
  t^3*(1-exp (x*t-B*t^2/2)*(1-t*(y-(2-B)*t)/4))

theorem pd (x y t B : ℝ) : HasDerivAt (p x y t) (dp x y t B) B := by
  have i := hasDerivAt_id' B
  have h := ((((i.const_sub 2).mul_const t).const_sub y).mul
    ((((i.mul_const (t^2)).div_const 2).const_sub (x*t)).exp)).add
      (((i.pow 2).mul_const (t^3)).div_const 2)
  refine h.congr_deriv ?_
  norm_num [dp];ring

theorem dpd (x y t B : ℝ) : HasDerivAt (dp x y t) (d2p x y t B) B := by
  have i := hasDerivAt_id' B
  have h := (((((((i.const_sub 2).mul_const t).const_sub y).mul_const (t^2)).div_const 2).const_sub t).mul
    ((((i.mul_const (t^2)).div_const 2).const_sub (x*t)).exp)).add (i.mul_const (t^3))
  refine h.congr_deriv ?_
  norm_num [d2p];ring

theorem d2p_sign {x y B t : ℝ} (hx : 2.12 ≤ x) (hy : y ≤ 5) (ht : |t| ≤ 0.39)
    (hb : B ∈ Icc (0:ℝ) 1) : d2p x y t B ≤ 0 := by
  have h₀ := hb.1
  have h₁ := hb.2
  have hu := (abs_le.mp ht).2
  have hl := (abs_le.mp ht).1
  have hc : 0 ≤ 2-B := by linarith
  unfold d2p
  rcases le_total 0 t with h|h
  · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [sub_nonpos]
    have hm : 77/40*t ≤ x*t-B*t^2/2 := by nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]
    have hq := sum_le_exp_of_nonneg (show 0 ≤ 1.925*t by positivity) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hq
    have hs : 1-1.25*t ≤ 1-t*(y-(2-B)*t)/4 := by
      linarith only [mul_le_mul_of_nonneg_left hy h,mul_nonneg hc (sq_nonneg t)]
    apply le_trans _ (mul_le_mul (hq.trans (exp_le_exp.mpr hm)) hs (by linarith) (exp_pos _).le)
    have h₂ : t^2 ≤ 0.39^2 := pow_le_pow_left₀ h hu _
    linarith only [h,mul_le_mul_of_nonneg_left hu h,mul_le_mul_of_nonneg_left h₂ h]
  apply mul_nonpos_of_nonpos_of_nonneg
  · rw [show t^3=t*t^2 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  rw [sub_nonneg]
  calc
    _ ≤ exp (x*t-B*t^2/2) * exp (-(x*t-B*t^2/2)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply le_trans _ (add_one_le_exp _)
      have hj : y-(2-B)*t ≤ 5.78 := by nlinarith
      linarith only [mul_le_mul_of_nonpos_left (show y-(2-B)*t ≤ 4*x by linarith) h,
        mul_nonneg h₀ (sq_nonneg t)]
    _ = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]

theorem interp {x y t B r s : ℝ} (hx : 2.12 ≤ x) (hy : y ≤ 5) (ht : |t| ≤ 0.39)
    (hb : B ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ residual x y 0 r t) (hs : 0 ≤ residual x y 1 s t) :
    0 ≤ residual x y B ((1-B)*r+B*s) t := by
  have hc : ConcaveOn ℝ (Icc 0 1) (p x y t) :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun B _ => (pd x y t B).continuousAt.continuousWithinAt)
      (fun B _ => (pd x y t B).hasDerivWithinAt)
      (fun B _ => (dpd x y t B).hasDerivWithinAt)
      (fun _ h => d2p_sign hx hy ht (interior_subset h))
  have h₁ : 0 ≤ 1-B := sub_nonneg.mpr hb.2
  have he := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    h₁ hb.1 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at he
  unfold p at he
  unfold residual val F₀ F₁ F₂ F₃ at *
  simp only [add_sub_cancel_left] at hr hs ⊢
  linarith only [he,mul_nonneg h₁ hr,mul_nonneg hb.1 hs]

#print axioms interp
end AppendixE.Fit.Scalar
