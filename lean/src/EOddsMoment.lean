import EOddsScale
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The logistic third-power second moment is below π/4. The fourth
order remainder of cosh is integrated against two Laplace tails,
so that no differentiation under a Fourier transform is needed. -/
noncomputable section
namespace AppendixE.Odds
open Real Set MeasureTheory Space
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

def laplace (r t : ℝ) := |t|^4*exp (-(r*|t|))

theorem laplace_eq {r : ℝ} (hr : 0 < r) :
    (∫ t, laplace r t) = 48*(1/r)^5 := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=5) (by norm_num) hr
  rw [show (5:ℝ)-1 = (↑(4:ℕ):ℝ) by norm_num] at hh
  simp only [Real.rpow_natCast] at hh
  have hg : Gamma 5 = 24 := by norm_num [Nat.factorial]
  rw [hg,show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
  unfold laplace
  rw [integral_comp_abs (f:=fun t => t^4*exp (-(r*t))),hh]
  ring

theorem laplace_int {r : ℝ} (hr : 0 < r) : Integrable (laplace r) volume :=
  Integrable.of_integral_ne_zero (by rw [laplace_eq hr]; positivity)

private theorem cubic (u : ℝ) (hu : 0 < u) :
    u^3-3*u^5 ≤ (u/(1+u^2))^3 := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ 6*u^7+8*u^9+3*u^11 by positivity]

theorem laplace_correction (t : ℝ) :
    laplace (3/2) t - 3*laplace (5/2) t ≤ t^4*K t^3 := by
  have hh := cubic _ (exp_pos (-|t|/2))
  rw [←K_abs t,K]
  unfold laplace
  rw [show -(3/2*|t|)=(3:ℕ)*(-|t|/2) by norm_num; ring,
    show -(5/2*|t|)=(5:ℕ)*(-|t|/2) by norm_num; ring, exp_nat_mul,exp_nat_mul,
    show |t|^4=t^4 by rw [show |t|^4=(|t|^2)^2 by ring,sq_abs];ring]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t^4)]

theorem quartic (t : ℝ) :
    t^2*K t^3 ≤ (4*K t^2-8*K t^3) -
      (laplace (3/2) t-3*laplace (5/2) t)/48 := by
  have h := (hasSum_cosh (t/2)).summable.sum_le_tsum (Finset.range 3)
    (fun n _ => by rw [pow_mul];positivity)
  rw [(hasSum_cosh _).tsum_eq] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [laplace_correction t,mul_le_mul_of_nonneg_right h (pow_nonneg (K_pos t).le 3),
    congrArg (fun x => x*(K t)^2) (K_cos t)]

theorem moment_strict : (∫ t, t^2*K t^3) < π/4 := by
  have h₃ : 0 < (3/2:ℝ) := by norm_num
  have h₅ : 0 < (5/2:ℝ) := by norm_num
  have ha : Integrable (fun t => 4*K t^2-8*K t^3) volume := (K2_int.const_mul 4).sub (K3_int.const_mul 8)
  have hb : Integrable (fun t => laplace (3/2) t-3*laplace (5/2) t) volume := (laplace_int h₃).sub ((laplace_int h₅).const_mul 3)
  have hc := integral_mono K_moment_bound.1 (ha.sub (hb.div_const 48)) quartic
  simp only [Pi.sub_apply] at hc
  rw [integral_sub ha (hb.div_const 48), integral_div,
    integral_sub (K2_int.const_mul 4) (K3_int.const_mul 8),
    integral_sub (laplace_int h₃) ((laplace_int h₅).const_mul 3),
    integral_const_mul,integral_const_mul,integral_const_mul, K_second,K_third,
    laplace_eq h₃,laplace_eq h₅] at hc
  linarith only [hc,pi_gt_d2]

#print axioms moment_strict
end AppendixE.Odds
