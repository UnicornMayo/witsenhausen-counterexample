import EReference

noncomputable section
namespace AppendixE.Ref
open Set Real
set_option maxHeartbeats 1800000

theorem delta_lower (z : ℝ) : 6.512 < delta z := by
  apply lt_delta.mpr
  have h := Rweak z (-z-6.512) (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1/2*z+1/2*(-z-6.512)= -3.256 by ring] at h
  have ha : 3.256 < R (-3.256) := by
    unfold R f
    rw [← sub_lt_iff_lt_add',Real.lt_sqrt (by norm_num)]
    norm_num
  unfold fixed
  linarith

theorem upper_end {x y z d : ℝ} (hx : fixed x d < d) (hy : fixed y d < d)
    (hz : z ∈ Icc x y) : delta z < d := by
  apply delta_lt.mpr
  rcases hz.1.eq_or_lt with rfl|h1
  · exact hx
  rcases hz.2.eq_or_lt with rfl|h2
  · exact hy
  let a := (y-z)/(y-x)
  let b := (z-x)/(y-x)
  have hp : 0<a := div_pos (sub_pos.mpr h2) (by linarith)
  have hq : 0<b := div_pos (sub_pos.mpr h1) (by linarith)
  have hu : 0 < y-x := by linarith
  have he : a+b=1 := by unfold a b; field_simp; ring
  have hf : a*x+b*y=z := by unfold a b; field_simp; ring
  have h1' := Rweak x y hp hq he
  have h2' := Rweak (-x-d) (-y-d) hp hq he
  rw [hf] at h1'
  rw [show a*(-x-d)+b*(-y-d) = -z-d by linear_combination -hf - d*he] at h2'
  unfold fixed at hx hy ⊢
  linarith only [h1',h2',mul_lt_mul_of_pos_left hx hp,mul_lt_mul_of_pos_left hy hq,
    congrArg (fun r : ℝ => r*d) he]

private theorem test {z d u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 1+((z+6.8)*5/106)^2 < u^2) (hb : 1+((-z-d+6.8)*5/106)^2 < v^2)
    (he : 4.488+u+v ≤ d) : fixed z d < d := by
  unfold fixed R f
  linarith only [(Real.sqrt_lt (by positivity) hu).mpr ha,
    (Real.sqrt_lt (by positivity) hv).mpr hb,he]

theorem upper_left {z : ℝ} (hz : z ∈ Icc (-3.75) 0) : delta z < 6.5385 := by
  refine upper_end ?_ ?_ hz
  · apply test (u:=1.011) (v:=1.018) <;> norm_num
  · apply test (u:=1.0502) (v:=1.0001) <;> norm_num

theorem upper_right {z : ℝ} (hz : z ∈ Icc 0 3.75) : delta z < 6.62 := by
  refine upper_end ?_ ?_ hz
  · apply test (u:=1.0502) (v:=1.0001) <;> norm_num
  · apply test (u:=1.117) (v:=1.0141) <;> norm_num

theorem upper_third {z : ℝ} (hz : z ∈ Icc 0 6.59) : delta z < 6.74 := by
  refine upper_end ?_ ?_ hz
  · apply test (u:=1.0502) (v:=1.0001) <;> norm_num
  · apply test (u:=1.183) (v:=1.047) <;> norm_num

theorem lower_right {z : ℝ} (hz : 0 ≤ z) : 4.488 + 2*f ((z+3.256)*5/106) ≤ delta z := by
  have hd := delta_lower z
  have ha := delta_eq z
  unfold fixed R at ha
  rw [show f ((-z-delta z+6.8)*5/106) = f ((z+delta z-6.8)*5/106) by
    unfold f; congr 1; ring] at ha
  have h := Rweak z (z+delta z-13.6) (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  unfold R at h
  rw [show (z+delta z-13.6+6.8)*5/106=(z+delta z-6.8)*5/106 by ring,
      show (1/2*z+1/2*(z+delta z-13.6)+6.8)*5/106=(z+delta z/2)*5/106 by ring] at h
  have hh : f ((z+3.256)*5/106) ≤ f ((z+delta z/2)*5/106) := by
    unfold f
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (by linarith) _)
  linarith only [hh,h,ha]

#print axioms delta_lower
#print axioms upper_left
#print axioms upper_right
#print axioms upper_third
#print axioms lower_right
end AppendixE.Ref
