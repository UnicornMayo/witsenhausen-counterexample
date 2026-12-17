import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The cosine remainder is increasing after division by the cube
of the angle. The endpoint π suffices for all Type 2 actions. -/
noncomputable section
namespace AppendixA.Locate
open Real Set
set_option maxHeartbeats 1200000

lemma mono0 {f g : ℝ → ℝ} {b : ℝ} (h : ∀ x : ℝ, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ g x) : MonotoneOn f (Icc 0 b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx).1 (interior_subset hx).2)

theorem sin_sub {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ π) : 0 ≤ sin y - y*cos y := by
  have h : MonotoneOn (fun x => sin x-x*cos x) (Icc 0 π) := by
    apply mono0 (g:=fun x => x*sin x)
    · intro x
      convert! (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1
      ring
    · intro x hx hxp
      exact mul_nonneg hx (sin_nonneg_of_nonneg_of_le_pi hx hxp)
  simpa using h (left_mem_Icc.mpr pi_pos.le) ⟨hy,hu⟩ hy

def N (x : ℝ) := 3-x^2/2-3*cos x-x*sin x

lemma N_deriv (x : ℝ) :
    HasDerivAt N (2*cos (x/2)*(2*sin (x/2)-x*cos (x/2))) x := by
  have h := hasDerivAt_id' x
  unfold N
  convert! (((((h.pow 2).div_const 2).const_sub 3).sub
    ((hasDerivAt_cos x).const_mul 3)).sub (h.mul (hasDerivAt_sin x))) using 1
  have hs := sin_two_mul (x/2)
  have hc := cos_two_mul (x/2)
  rw [show (2:ℝ)*(x/2)=x by ring] at hs hc
  norm_num
  rw [hs,hc]
  ring

lemma N_nonneg {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ π) : 0 ≤ N y := by
  have h : MonotoneOn N (Icc 0 π) := by
    apply mono0 N_deriv
    intro x hx hxp
    have hp := sin_sub (y:=x/2) (by linarith) (by linarith [pi_pos])
    have hq := cos_nonneg_of_neg_pi_div_two_le_of_le (x:=x/2)
      (by linarith [pi_pos]) (by linarith)
    exact mul_nonneg (by positivity) (by linarith)
  have ht := h (left_mem_Icc.mpr pi_pos.le) ⟨hy,hu⟩ hy
  rwa [show N 0=0 by norm_num [N]] at ht

def rem (v : ℝ) := (v^2/2-1+cos v)/v^3

lemma rem_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt rem (N x / x^4) x := by
  have h := hasDerivAt_id' x
  unfold rem N
  convert! ((((h.pow 2).div_const 2).sub_const 1).add (hasDerivAt_cos x)).div
    (h.pow 3) (by simp only [Pi.pow_apply]; positivity) using 1
  norm_num
  field_simp
  ring

theorem rem_mono : MonotoneOn rem (Ioc 0 π) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 π)
    (fun _ h => (rem_deriv h.1).continuousAt.continuousWithinAt)
    (fun _ h => (rem_deriv (interior_subset h).1).hasDerivWithinAt) ?_
  intro x hx
  have hp := interior_subset hx
  exact div_nonneg (N_nonneg hp.1.le hp.2) (by positivity)

theorem rem_pi : rem π ≤ 0.096 := by
  rw [rem,cos_pi,div_le_iff₀ (by positivity)]
  have a := pow_le_pow_left₀ (by norm_num : 0 ≤ (3.14:ℝ)) pi_gt_d2.le 3
  have b := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
  linarith only [a,b]

lemma sq3 : √3 ≤ 1.733 := by
  rw [sqrt_le_iff]
  norm_num

lemma scaled_pi {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.8) : √3*t ≤ π := by
  linarith only [hu,pi_gt_d2,mul_le_mul_of_nonneg_right sq3 ht]

theorem cosine {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.8) :
    (1.5-0.5*t)*t^2 ≤ 1-cos (√3*t) := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  have hv : 0 < √3*t := by positivity
  have ht' := (rem_mono (show √3*t ∈ Ioc 0 π from ⟨hv,scaled_pi ht hu⟩)
    (right_mem_Ioc.mpr pi_pos) (scaled_pi ht hu)).trans rem_pi
  rw [rem,div_le_iff₀ (by positivity),mul_pow,mul_pow,sq_sqrt (by norm_num),
    show (√3)^3 = 3*√3 by rw [pow_succ,sq_sqrt (by norm_num)]] at ht'
  linarith only [ht',mul_le_mul_of_nonneg_right sq3 (pow_nonneg ht 3),pow_pos h 3]

#print axioms rem_mono
#print axioms cosine
end AppendixA.Locate
