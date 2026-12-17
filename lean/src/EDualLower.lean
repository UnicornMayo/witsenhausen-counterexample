import EDualPower
import EDualScore

/-! A common test for the two lower bounds. -/
noncomputable section
namespace AppendixE.Dual
open Real End.Heat Fit
set_option maxHeartbeats 4500000
set_option maxRecDepth 8900

def mainL (P : ℝ → ℝ → ℝ) (k d x : ℝ) := P d x+k*(d-x)

def firstL (P : ℝ → ℝ → ℝ) (k d y : ℝ) :=
  let x := 2.2-y
  (mainL P k d x - 2*x*y^3-6*y^2)*(2+bump (d*y))+2*d*bump (d*y)*y^3

def lastL (P : ℝ → ℝ → ℝ) (k d y : ℝ) :=
  let x := d-2.2+y
  (mainL P k d x + 2*x*y^3-6*y^2)*(2+bump (d*y))+2*d*bump (d*y)*y^3

def corr (d x : ℝ) := 2*cube (x-(d-2.2))-2*cube (2.2-x)
def corr' (d x : ℝ) := 2*dc (x-(d-2.2))+2*dc (2.2-x)

theorem corr_mod (d : ℝ) : Mod (corr d) :=
  ((Mod.const 2).mul (cube_mod (Mod.id.sub (Mod.const (d-2.2))))).sub
    ((Mod.const 2).mul (cube_mod ((Mod.const 2.2).sub Mod.id)))

theorem corr_deriv (d x : ℝ) : HasDerivAt (corr d) (corr' d x) x := by
  have ha := (cube_deriv _).comp x ((hasDerivAt_id' x).sub_const (d-2.2))
  have hb := (cube_deriv _).comp x ((hasDerivAt_id' x).const_sub 2.2)
  refine ((ha.const_mul 2).sub (hb.const_mul 2)).congr_deriv ?_
  unfold corr';ring

theorem middle {d x : ℝ} (hd : 5.8 ≤ d) (hu : d ≤ 8.26) (ha : 2.2 ≤ x) (hb : x ≤ d-2.2) :
    0 ≤ mainL p₂ 0 d x ∧ 0 ≤ mainL p₃ 6 d x := by
  have hh : 1.36*d ≤ (d-x)*x := by
    linarith only [hd,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hx : 0 ≤ x := by linarith
  have hp : 0 ≤ d := by linarith
  have he : d*x ≤ 81 := mul_le_mul (by linarith : d ≤ 9) (by linarith : x ≤ 9) hx
    (by norm_num) |>.trans (by norm_num)
  simp only [mainL,p₂,p₃]
  exact ⟨by linarith only [hd,hb,mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_right hh hx],by linarith only [hb,he,mul_le_mul_of_nonneg_right hh (sq_nonneg x),mul_le_mul_of_nonneg_left ha (mul_nonneg hp hx)]⟩

theorem valid_low {P : ℝ → ℝ → ℝ} {k d L : ℝ}
    (h₁ : Region 5.8 8.26 (firstL P k) false) (h₂ : Region 5.8 8.26 (lastL P k) false)
    (hl : 5.8 ≤ d) (hu : d ≤ 8.26) (ha : |L| ≤ d*(d/2-2.2))
    (hb : ∀ x, 2.2 ≤ x → x ≤ d-2.2 → 0 ≤ mainL P k d x) :
    Valid d L k (fun x => -P d x) (corr d) (corr' d) := by
  have hd : 0 ≤ d := by linarith
  intro x
  have h' := abs_le.mp ha
  rcases _root_.le_total x 2.2 with h|h
  · have hy := sub_nonneg.mpr h
    have ht := h₁ d (2.2-x) hl hu hy (by simp)
    have hh := score_lo hd (mul_nonneg hd hy) (show d*(2.2-x) ≤ L-d*(x-d/2) by linarith [h'.1])
    have hz := bump_nn (mul_nonneg hd hy)
    rw [le_sub_comm,div_le_iff₀ (by positivity)] at hh
    simp only [firstL,sub_sub_cancel,mainL] at ht
    simp only [corr,corr',cube,dc,max_eq_right (show x-(d-2.2) ≤ 0 by linarith),max_eq_left hy]
    apply nonneg_of_mul_nonneg_left _ (show 0 < 2+bump (d*(2.2-x)) by positivity)
    linarith only [ht,mul_le_mul_of_nonneg_right hh (pow_nonneg hy 3)]
  rcases _root_.le_total x (d-2.2) with hq|hq
  · have ht := hb x h hq
    simp only [corr,corr',cube,dc,max_eq_right (sub_nonpos.mpr hq),max_eq_right (sub_nonpos.mpr h)]
    unfold mainL at ht; linarith only [ht]
  have hy := sub_nonneg.mpr hq
  have ht := h₂ d (x-(d-2.2)) hl hu hy (by simp)
  have hh := score_hi hd (mul_nonneg hd hy)
    (show d*(x-(d-2.2)) ≤ -(L-d*(x-d/2)) by linarith [h'.2])
  have hz := bump_nn (mul_nonneg hd hy)
  rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)] at hh
  simp only [lastL,add_sub_cancel,mainL] at ht
  simp only [corr,corr',cube,dc,max_eq_left hy,max_eq_right (sub_nonpos.mpr h)]
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2+bump (d*(x-(d-2.2))) by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_right hh (pow_nonneg hy 3)]

#print axioms valid_low
end AppendixE.Dual
