import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing of stationary denominators, including the weight after the Gaussian substitution. -/

noncomputable section
namespace AppendixA.Stationary
open Real Set

set_option maxHeartbeats 1200000

lemma from_zero {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (h0 : f 0 = 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ f z := by
  have mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  exact h0 ▸ mono (Set.mem_Ici.mpr le_rfl) hz hz

theorem odd_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ z * cosh z - sinh z := by
  apply from_zero (f := fun x => x * cosh x - sinh x) (g := fun x => x * sinh x) _ _ _ hz
  · intro x
    convert ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1 <;> try rfl
    ring
  · simp
  · intro x hx
    exact mul_nonneg hx (sinh_nonneg_iff.mpr hx)

theorem x_sinh {z : ℝ} (hz : 0 ≤ z) : 2*(cosh z-1) ≤ z * sinh z := by
  apply sub_nonneg.mp
  apply from_zero (f := fun x => x * sinh x - 2*(cosh x-1))
    (g := fun x => x * cosh x - sinh x) _ _ _ hz
  · intro x
    convert ((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub
      (((hasDerivAt_cosh x).sub_const 1).const_mul 2) using 1 <;> try rfl
    ring
  · simp
  · intro x hx
    exact odd_nonneg hx

def diff (x : ℝ) :=
  1 + x*cosh x*sinh x - x^2 - 3*(cosh x)^2 + 2*cosh x + 2*x*sinh x

def d1 (x : ℝ) :=
  x*((cosh x)^2+(sinh x)^2+2*cosh x-2)+sinh x*(4-5*cosh x)

lemma diff_deriv (x : ℝ) : HasDerivAt diff (d1 x) x := by
  have h := hasDerivAt_id' x
  have c := hasDerivAt_cosh x
  have s := hasDerivAt_sinh x
  unfold diff d1
  convert ((((((h.mul c).mul s).const_add 1).sub (h.pow 2)).sub
    ((c.pow 2).const_mul 3)).add (c.const_mul 2)).add ((h.const_mul 2).mul s) using 1 <;> try rfl
  norm_num [Pi.mul_apply]
  ring

lemma d1_deriv (x : ℝ) :
    HasDerivAt d1 ((4*cosh x+2)*x*sinh x-2*(4*cosh x+1)*(cosh x-1)) x := by
  have h := hasDerivAt_id' x
  have c := hasDerivAt_cosh x
  have s := hasDerivAt_sinh x
  unfold d1
  convert (h.mul ((((c.pow 2).add (s.pow 2)).add (c.const_mul 2)).sub_const 2)).add
    (s.mul ((c.const_mul 5).const_sub 4)) using 1 <;> try rfl
  norm_num [Pi.add_apply,Pi.pow_apply]
  linarith only [cosh_sq_sub_sinh_sq x]

lemma diff_pos {z : ℝ} (hz : 0 ≤ z) : 0 ≤ diff z := by
  apply from_zero diff_deriv (by simp [diff]; norm_num) _ hz
  intro x hx
  apply from_zero d1_deriv (by simp [d1]) _ hx
  intro u hu
  have hp := one_le_cosh u
  have h := mul_le_mul_of_nonneg_left (x_sinh hu) (show 0 ≤ 4*cosh u+2 by linarith)
  linarith only [h,hp]
end AppendixA.Stationary

namespace AppendixA.Stationary
open Real Set
set_option maxHeartbeats 1200000

def Q (S z : ℝ) := S * exp (-z) + (S-1+z)*exp z

def E (c z : ℝ) := (c+2)*cosh z-2

lemma E_pos {c : ℝ} (hc : 1 ≤ c) (z : ℝ) : 0 < E c z := by
  unfold E
  nlinarith [one_le_cosh z]

lemma Q_pos {S : ℝ} (hS : 1 ≤ S) (z : ℝ) : 0 < Q S z := by
  unfold Q
  have hs : 0 < S := by linarith
  by_cases hz : 0 ≤ z
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by linarith) (exp_pos z).le)
  have he : exp z ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e1 := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr (le_of_not_ge hz))
  have e2 := mul_le_mul_of_nonneg_right hS (exp_pos (-z)).le
  have e3 := mul_le_mul_of_nonneg_right hS (exp_pos z).le
  linarith only [e1,e2,e3,add_one_le_exp (-z)]

lemma Q_eq (S z : ℝ) :
    Q S z = (2*S-1)*cosh z+z*sinh z+(z*cosh z-sinh z) := by
  rw [Q,← cosh_add_sinh z,← cosh_sub_sinh z]
  ring

lemma Q_neg_le {z : ℝ} (hz : 0 ≤ z) (S : ℝ) : Q S (-z) ≤ Q S z := by
  rw [Q_eq,Q_eq,cosh_neg,sinh_neg]
  linarith only [odd_nonneg hz]

lemma harmonic {S z : ℝ} (hS : 1 ≤ S) (hz : 0 ≤ z) :
    1/Q S z + 1/Q S (-z) ≤ 2/E (2*S-1) z := by
  have ep := E_pos (c:=2*S-1) (by linarith) z
  have p := Q_pos hS z
  have n := Q_pos hS (-z)
  have d : (Q S z + Q S (-z)) * E (2*S-1) z ≤ 2 * (Q S z * Q S (-z)) := by
    have h := diff_pos hz
    unfold diff at h
    have k := cosh_sq_sub_sinh_sq z
    have b := mul_nonneg (show 0 ≤ (S-1)*cosh z from
      mul_nonneg (by linarith) (cosh_pos z).le) (sub_nonneg.mpr (x_sinh hz))
    rw [Q_eq,Q_eq,cosh_neg,sinh_neg,E]
    linarith only [h,k,congrArg (fun a => a*z^2) k,b]
  rw [div_add_div _ _ p.ne' n.ne']
  rw [div_le_div_iff₀ (mul_pos p n) ep]
  linarith only [d]

end AppendixA.Stationary
