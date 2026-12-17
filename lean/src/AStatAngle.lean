import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp uniform angular constant for the stationary integral. -/
noncomputable section
namespace AppendixA
open Real Set
set_option maxHeartbeats 1200000

def statKappa : ℝ := 5 / (1 + 2 * arcsin (2/3) / π)^2 - 1

lemma small_angle : arcsin (2/3) ≤ 0.73 := by
  let x : ℝ := 73/300
  have h := Real.sin_bound (x:=x) (by norm_num [x])
  have hp : 0.24092 ≤ sin x := by
    have t := (abs_le.mp h).1
    rw [abs_of_pos (show 0 < x by norm_num [x])] at t
    unfold x at *
    linarith
  have hq : sin x ≤ 1/4 := by
    exact (sin_lt (show 0 < x by norm_num [x])).le.trans (by norm_num [x])
  have hh : (2:ℝ)/3 ≤ sin 0.73 := by
    rw [show (0.73:ℝ) = 3*x by norm_num [x],sin_three_mul]
    have hpoly : 0 ≤ 3-4*((sin x)^2+sin x*0.24092+0.24092^2) := by
      nlinarith [mul_nonneg (show 0 ≤ sin x by linarith) (sub_nonneg.mpr hq)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) hpoly]
  have ht := arcsin_le_arcsin hh
  rwa [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_d4])] at ht

theorem statKappa_gt : (1.33:ℝ) < statKappa := by
  have hp : 0 ≤ arcsin (2/3) := arcsin_nonneg.mpr (by norm_num)
  have hi : 1 + 2 * arcsin (2/3) / π ≤ 1.4648 := by
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ pi_pos]
    linarith only [pi_gt_d4,small_angle]
  have hp' : 0 < 1 + 2 * arcsin (2/3) / π := by positivity
  rw [statKappa,lt_sub_iff_add_lt,lt_div_iff₀ (pow_pos hp' _)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) hp'.le,hi]

namespace Stationary

def a (x : ℝ) := π / 2 + arcsin x
def s (x : ℝ) := √(1-x^2)
def J (x : ℝ) := a x - 3*s x/(2-x)
def H (x : ℝ) := (1+x)/(a x)^2
def H' (x : ℝ) := 1 / (a x)^2 - 2*(1+x) / ((a x)^3*s x)
def H'' (x : ℝ) := 2*(1+x)*(3*s x - (2-x)*a x)/((a x)^4*(s x)^3)

variable {x : ℝ}

lemma a_pos (hx : 0 ≤ x) : 0 < a x := by
  have ha := arcsin_nonneg.mpr hx
  unfold a; positivity

lemma ax (hx : x ∈ Icc (0:ℝ) (2/3)) : 0 < 1-x^2 := by
  obtain ⟨hl,hu⟩ := hx
  nlinarith

lemma s_pos (hx : x ∈ Icc (0:ℝ) (2/3)) : 0 < s x := sqrt_pos.mpr (ax hx)
lemma s_sq (hx : x ∈ Icc (0:ℝ) (2/3)) : s x ^2 = 1-x^2 := sq_sqrt (ax hx).le

lemma da (hx : x ∈ Icc (0:ℝ) (2/3)) : HasDerivAt a (1/s x) x :=
  (hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).const_add _

lemma ds (hx : x ∈ Icc (0:ℝ) (2/3)) : HasDerivAt s (-x/s x) x := by
  unfold s
  convert ((((hasDerivAt_id' x).pow 2).const_sub 1).sqrt (ax hx).ne') using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  ring

lemma dj (hx : x ∈ Icc (0:ℝ) (2/3)) :
    HasDerivAt J ((1+x)^2/((2-x)^2*s x)) x := by
  have hs := s_pos hx
  have hu : 0 < 2-x := by linarith [hx.2]
  unfold J
  convert (da hx).sub (((ds hx).const_mul 3).div ((hasDerivAt_id' x).const_sub 2) hu.ne') using 1 <;> try rfl
  field_simp
  linarith only [s_sq hx]

lemma j_nonneg (hx : x ∈ Icc (0:ℝ) (2/3)) : 0 ≤ J x := by
  have mono : MonotoneOn J (Icc 0 (2/3)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun _ h => (dj h).continuousAt.continuousWithinAt)
      (fun _ h => (dj (interior_subset h)).hasDerivWithinAt)
      (fun _ h => by have := s_pos (interior_subset h); positivity)
  have hp : 0 ≤ J 0 := by
    simp [J,a,s]
    linarith [pi_gt_d2]
  exact hp.trans (mono (left_mem_Icc.mpr (by norm_num)) hx hx.1)

lemma dh (hx : x ∈ Icc (0:ℝ) (2/3)) : HasDerivAt H (H' x) x := by
  have hp := a_pos hx.1
  have hs := s_pos hx
  unfold H H'
  convert ((hasDerivAt_id' x).const_add 1).div ((da hx).pow 2) (by
    simp only [Pi.pow_apply]; positivity) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp

lemma dh' (hx : x ∈ Icc (0:ℝ) (2/3)) : HasDerivAt H' (H'' x) x := by
  have hp := a_pos hx.1
  have hs := s_pos hx
  unfold H' H''
  convert (((hasDerivAt_const x (1:ℝ)).div ((da hx).pow 2)
    (by simp only [Pi.pow_apply]; positivity))).sub
      ((((hasDerivAt_id' x).const_add 1).const_mul 2).div
        (((da hx).pow 3).mul (ds hx)) (by simp only [Pi.mul_apply,Pi.pow_apply]; positivity)) using 1 <;> try rfl
  norm_num [Pi.pow_apply,Pi.mul_apply]
  field_simp
  linarith only [congrArg (fun y => a x * y) (s_sq hx)]

lemma h_concave : ConcaveOn ℝ (Icc 0 (2/3)) H := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (fun _ h => (dh h).continuousAt.continuousWithinAt)
    (fun _ h => (dh (interior_subset h)).hasDerivWithinAt)
    (fun _ h => (dh' (interior_subset h)).hasDerivWithinAt) ?_
  intro x h
  have hx := interior_subset h
  have hp := a_pos hx.1
  have hs := s_pos hx
  have hu : 0 < 2-x := by linarith [hx.2]
  have hj := j_nonneg hx
  rw [J,sub_nonneg,div_le_iff₀ hu] at hj
  unfold H''
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith)) (by positivity)

#print axioms h_concave
#print axioms statKappa_gt
end Stationary
end AppendixA

namespace AppendixA.Stationary
open Real Set
set_option maxHeartbeats 1600000

lemma kappa_eq :
    3*(π/2)^2 * H (2/3) = 1+statKappa := by
  have hp := arcsin_nonneg.mpr (show 0 ≤ (2:ℝ)/3 by norm_num)
  rw [statKappa,H,a]
  have hs : 0 < π / 2 + arcsin (2/3) := by positivity
  have ht : 0 < 1 + 2 * arcsin (2/3) / π := by positivity
  field_simp
  ring

lemma H_zero : (π/2)^2 * H 0 = 1 := by
  simp only [H,a,arcsin_zero,add_zero]
  field_simp

theorem angular_sq {c : ℝ} (hc : 1 ≤ c) :
    (c+statKappa)*(π+2*arcsin (2/(c+2)))^2 ≤ (c+4)*π^2 := by
  let x := 2/(c+2)
  have hcp : 0 < c+2 := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : 0 ≤ (c-1)/(c+2) := div_nonneg (by linarith) hcp.le
  have h3 : 0 ≤ 3/(c+2) := by positivity
  have hc' : (c-1)/(c+2)+3/(c+2) = 1 := by field_simp; ring
  have b := h_concave.2 (left_mem_Icc.mpr (by norm_num))
    (right_mem_Icc.mpr (by norm_num)) hn h3 hc'
  simp only [smul_eq_mul,mul_zero,zero_add] at b
  rw [show 3/(c+2)*(2/3)=x by unfold x; ring] at b
  have b' : (c-1) * H 0 + 3 * H (2/3) ≤ (c+2) * H x := by
    field_simp at b
    linarith only [b]
  have d : c+statKappa ≤ (c+2)*(π/2)^2*H x := by
    linarith only [mul_le_mul_of_nonneg_left b' (sq_nonneg (π/2)),kappa_eq,
      congrArg (fun y => (c-1)*y) H_zero]
  have he : (c+2)*(π/2)^2*H x = (c+4)*π^2/(π+2*arcsin x)^2 := by
    have ht := arcsin_nonneg.mpr hx
    unfold H a
    field_simp
    linarith only [show x*(c+2)=2 by unfold x; field_simp]
  rw [he,le_div_iff₀ (show 0 < (π+2*arcsin x)^2 by
    have := arcsin_nonneg.mpr hx; positivity)] at d
  exact d

theorem angular {c : ℝ} (hc : 1 ≤ c) :
    (π+2*arcsin (2/(c+2))) / √(c*(c+4)) ≤ π / √(c*(c+statKappa)) := by
  have hp : 0 < c := by linarith
  have hk : 0 < statKappa := by linarith [statKappa_gt]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (angular_sq hc) hp.le]

#print axioms angular
end AppendixA.Stationary
