import EReference
import AExp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! Geometry of the three reference groups. -/
noncomputable section
namespace AppendixE.End.Ref
open Real Set
set_option maxHeartbeats 1300000

def R (z : ℝ) := 2.244+√(1+((z+6.8)*5/106)^2)
def left (z : ℝ) := z-R (-z)
def right (z : ℝ) := z+R z
def width (z : ℝ) := R z+R (-z)

theorem radius_eq (z : ℝ) : R z = AppendixE.Ref.R z := rfl
theorem lip' {x y : ℝ} (h : x ≤ y) : R x-R y ≤ (y-x)*5/106 := by
  have hh := AppendixE.Ref.Rlip x y
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
  rw [radius_eq,radius_eq]
  linarith only [(abs_le.mp hh).2]

theorem floor (z : ℝ) : 3.244 ≤ R z := by
  have h := le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ 1+((z+6.8)*5/106)^2 by nlinarith)
  unfold R
  linarith

theorem mono_R {x y : ℝ} (h : |x+6.8| ≤ |y+6.8|) : R x ≤ R y := by
  apply add_le_add le_rfl
  apply sqrt_le_sqrt
  apply add_le_add le_rfl
  rw [div_pow,div_pow]
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by rw [abs_mul,abs_mul];exact mul_le_mul_of_nonneg_right h (abs_nonneg _))) (by norm_num)

theorem left_strict : StrictMono left := by
  intro x y h
  unfold left
  linarith [lip' (neg_le_neg h.le)]

theorem right_strict : StrictMono right := by
  intro x y h
  unfold right
  linarith [lip' h.le]

abbrev N := AppendixE.Ref.next

theorem step (z : ℝ) : left (N z) = right z := (AppendixE.Ref.defining z).1

theorem gap (z : ℝ) : N z-z = R z+R (-(N z)) := by
  have h := step z
  unfold left right at h
  linarith

theorem gap_lower (z : ℝ) : 6.488 ≤ N z-z := by
  rw [gap]
  linarith [floor z, floor (-(N z))]

theorem mono_N : StrictMono N := fun _ _ h => left_strict.lt_iff_lt.mp
  (by rw [step,step]; exact right_strict h)

theorem top₁ {z : ℝ} (h : z ≤ 26) : N z ≤ 35 := by
  apply left_strict.le_iff_le.mp
  rw [step]
  apply (right_strict.monotone h).trans
  have h₁ : R 26 ≤ 4.2 := by
    unfold R; rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]; norm_num
  have h₂ : R (-35) ≤ 4.2 := by
    unfold R; rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]; norm_num
  unfold right left
  linarith

theorem top₂ {z : ℝ} (h : z ≤ 35) : N z ≤ 45 := by
  apply left_strict.le_iff_le.mp
  rw [step]
  apply (right_strict.monotone h).trans
  have h₁ : R 35 ≤ 4.6 := by
    unfold R; rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]; norm_num
  have h₂ : R (-45) ≤ 4.6 := by
    unfold R; rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]; norm_num
  unfold right left
  linarith

theorem upper (z : ℝ) (hl : -55 ≤ z) (hu : z ≤ 45) : R z ≤ 5 := by
  have h : R 45 ≤ 5 := by
    unfold R; rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)]; norm_num
  exact (mono_R (by rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 45+6.8)]; constructor <;> linarith)).trans h

theorem top₃ {z : ℝ} (h : z ≤ 45) : N z ≤ 55 := by
  apply left_strict.le_iff_le.mp
  rw [step]
  apply (right_strict.monotone h).trans
  unfold right left
  linarith [upper 45 (by norm_num) le_rfl,upper (-55) le_rfl (by norm_num)]

theorem below {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) : N z-z ≤ 10 := by
  rw [gap]
  have hh := upper (-N z) (neg_le_neg (top₃ hu)) (by linarith [gap_lower z])
  linarith [upper z (by linarith) (by linarith)]

theorem tangent (z : ℝ) : 2.244+0.55+0.83*|(z+6.8)*5/106| ≤ R z := by
  let v := (z+6.8)*5/106
  rw [add_assoc]
  apply add_le_add le_rfl
  apply le_sqrt_of_sq_le
  change (0.55+0.83*|v|)^2 ≤ 1+v^2
  nlinarith only [sq_nonneg (0.83-0.55*|v|),sq_abs v,sq_nonneg v]

theorem gap_ratio {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) :
    right z / 25 ≤ (N z-z)/2-2.65 := by
  have h₁ := tangent z
  have h₂ := tangent (-N z)
  rw [abs_of_pos (by linarith : 0 < (z+6.8)*5/106)] at h₁
  rw [abs_of_neg (by linarith [gap_lower z] : (-N z+6.8)*5/106 < 0)] at h₂
  unfold right
  linarith only [h₁,h₂,gap z,gap_lower z,hu,upper z (by linarith) (by linarith)]

theorem after {z : ℝ} (hl : 13.78 ≤ z) : 7 ≤ N z-z := by
  have h₁ : 3.62 ≤ R 13.78 := by
    unfold R; rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)]; norm_num
  have h₂ : 3.40 ≤ R (-20) := by
    unfold R; rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)]; norm_num
  have h₃ : R 13.78 ≤ R z := mono_R (by
    rw [abs_of_pos (by norm_num : 0 < (13.78:ℝ)+6.8),abs_of_pos (by linarith : 0 < z+6.8)]
    linarith)
  have h₄ : R (-20) ≤ R (-(N z)) := mono_R (by
    rw [abs_of_neg (by norm_num : (-20:ℝ)+6.8 < 0),abs_of_neg (by linarith [gap_lower z] : -(N z)+6.8 < 0)]
    linarith [gap_lower z])
  linarith [gap z]

theorem midpoint {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) : (N z+z)/2 ≤ right z := by
  have h₁ : R (-N z) ≤ R z := mono_R (by
    rw [abs_of_pos (by linarith : 0 < z+6.8),abs_of_neg (by linarith [gap_lower z] : -N z+6.8 < 0)]
    linarith [below hl hu])
  unfold right
  linarith [gap z]

#print axioms gap_ratio
#print axioms after
end AppendixE.End.Ref
