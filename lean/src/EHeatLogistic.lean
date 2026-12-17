import EEndHeatValid
import EFitDecay
import AFinishExp

/-! An elementary upper bound for the exponential moment of the logistic
density. The first four terms of a geometric series around 1/2 have an
error of known sign on the whole positive half-line. -/
noncomputable section
namespace AppendixE.Laplace
open Real MeasureTheory Filter Set Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

def q (x : ℝ) := exp (-x)/(1+exp (-x))^2
def E (a x : ℝ) := exp (a*x)
def F (s i x : ℝ) := E (s-i) x/(s-i)
def U (s a x : ℝ) :=
  -(E (s-1) x/(1+exp (-x))) +
    s*(a/81*F s 1 x-8/9*F s 2 x+16/27*F s 3 x-16/81*F s 4 x)

def grad (s a x : ℝ) :=
  let z := exp (-x)
  E s x*q x + s*E s x*(a/81*z-8/9*z^2+16/27*z^3-16/81*z^4-z/(1+z))

def moment (s : ℝ) := -U (-s) 80 0 - U s 81 0

variable {s a x : ℝ}

theorem dE (a x : ℝ) : HasDerivAt (E a) (a*E a x) x := by
  simpa only [E,mul_one,mul_comm] using! ((hasDerivAt_id' x).const_mul a).exp

theorem dF (s i x : ℝ) (hi : s < i) : HasDerivAt (F s i) (E (s-i) x) x := by
  exact ((dE (s-i) x).div_const _).congr_deriv (by
    refine mul_div_cancel_left₀ _ (sub_ne_zero.mpr hi.ne))

theorem shift (s x : ℝ) (n : ℕ) : E (s-n) x = E s x*exp (-x)^n := by
  rw [E,E,←exp_nat_mul,←exp_add];ring_nf

theorem dU (hs : s < 1) (a x : ℝ) : HasDerivAt (U s a) (grad s a x) x := by
  have hh : HasDerivAt (fun x : ℝ => 1+exp (-x)) (0 + exp (-x)*(-1)) x :=
    (hasDerivAt_const x 1).add (hasDerivAt_id' x).neg.exp
  refine (((dE (s-1) x).div hh (by dsimp; positivity)).neg.add
    (((((dF s 1 x hs).const_mul (a/81)).sub ((dF s 2 x (by linarith)).const_mul (8/9))).add
      ((dF s 3 x (by linarith)).const_mul (16/27))).sub
        ((dF s 4 x (by linarith)).const_mul (16/81)) |>.const_mul s)).congr_deriv ?_
  have h1 := shift s x 1
  have h2 := shift s x 2
  have h3 := shift s x 3
  have h4 := shift s x 4
  norm_num at h1 h2 h3 h4
  dsimp only [grad,q]
  rw [h1,h2,h3,h4]
  field_simp
  ring

theorem upper (hs : 0 ≤ s) (hx : 0 ≤ x) : E s x*q x ≤ grad s 81 x := by
  refine le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs (exp_pos _).le) ?_)
  have hl := exp_pos (-x)
  have hu : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ha : |1-2*exp (-x)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 4
  rw [show |1-2*exp (-x)|^4 = (1-2*exp (-x))^4 by rw [←abs_pow,abs_of_nonneg (by positivity)]] at hb
  rw [sub_nonneg,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb hl.le,sq_nonneg (exp (-x))]

theorem lower (hs : s ≤ 0) (x : ℝ) : E s x*q x ≤ grad s 80 x := by
  refine le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hs (exp_pos _).le) ?_)
  rw [sub_nonpos,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (exp_pos (-x)).le (show 0 ≤ (1-2*exp (-x))^4 by positivity)]

theorem even (x : ℝ) : q (-x) = q x := by
  rw [q,q,neg_neg,exp_neg]
  field_simp
  ring

theorem E_zero (hs : s < 0) : Tendsto (E s) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => s*x) atTop atBot :=
    tendsto_atBot.2 fun b => (eventually_ge_atTop (b/s)).mono fun x hx =>
      by simpa only [mul_comm] using! (div_le_iff_of_neg hs).mp hx
  exact tendsto_exp_atBot.comp h

theorem U_zero (hs : s < 1) (a : ℝ) : Tendsto (U s a) atTop (𝓝 0) := by
  have h (i : ℝ) (hi : s < i) : Tendsto (F s i) atTop (𝓝 0) := by
    simpa only [zero_div] using! (E_zero (sub_neg.mpr hi)).div_const (s-i)
  have hc : Tendsto (fun x : ℝ => 1+exp (-x)) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have he := ((E_zero (sub_neg.mpr hs)).div hc (by norm_num)).neg.add
    (((((h 1 hs).const_mul (a/81)).sub ((h 2 (by linarith)).const_mul (8/9))).add
      ((h 3 (by linarith)).const_mul (16/27))).sub ((h 4 (by linarith)).const_mul (16/81))
        |>.const_mul s)
  simpa only [U,zero_div,neg_zero,mul_zero,add_zero,sub_zero] using! he

#print axioms dU
#print axioms upper
#print axioms lower
end AppendixE.Laplace
