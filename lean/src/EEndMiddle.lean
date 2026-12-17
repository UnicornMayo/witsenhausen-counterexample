import EEndFar

/-! Geometry of the two pieces of the exterior cost. All switch
arguments in this namespace are actual positions in initial-state
coordinates. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set
set_option maxHeartbeats 2400000

def slope (z : ℝ) := 0.277+0.0008*z
def h (z x : ℝ) := z+5.145+0.052*z+slope z*(x-z)
def d (z : ℝ) := z+7.93
def w (z x : ℝ) := d z-h z x
def cut (z x : ℝ) := (d z+h z x)/2-2.125/w z x
def start (z : ℝ) := z+2.16
def stop (z : ℝ) := z+4.2

structure Window (z x : ℝ) : Prop where
  low : 7.30 ≤ z
  high : z < 17
  first : z+2.16 ≤ x
  last : x ≤ z+4.2

variable {z x : ℝ}

theorem radius (hl : 7.30 ≤ z) (hu : z < 17) : 3.444 ≤ R z ∧ R z ≤ 3.748 := by
  have h₁ : R 7.30 ≤ R z := mono_R (by
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7.30+6.8),abs_of_nonneg (by linarith)];linarith)
  have h₂ : R z ≤ R 17 := mono_R (by
    rw [abs_of_nonneg (by linarith : 0 ≤ z+6.8),abs_of_nonneg (by norm_num)];linarith)
  exact ⟨(Log.rlo (by norm_num)).trans h₁,h₂.trans (Log.rhi (by norm_num) (by norm_num))⟩

theorem at_right (hl : 7.30 ≤ z) (hu : z < 17) : Window z (right z) := by
  obtain ⟨h₁,h₂⟩ := radius hl hu
  exact ⟨hl,hu,by unfold right;linarith,by unfold right;linarith⟩

theorem Window.between (hx : Window z x) {y : ℝ} (hy : y ∈ uIcc (right z) x) : Window z y := by
  have hq := at_right hx.low hx.high
  exact ⟨hx.low,hx.high,(le_min hq.first hx.first).trans hy.1,hy.2.trans (max_le hq.last hx.last)⟩

theorem Window.slopes (hx : Window z x) : 0.282 ≤ slope z ∧ slope z ≤ 0.291 := by
  unfold slope
  constructor <;> linarith [hx.low,hx.high]

theorem Window.gap (hx : Window z x) :
    2.50 ≤ h z x-x ∧ h z x-x ≤ 4.51 ∧ 0.678 ≤ w z x ∧ w z x ≤ 1.80 := by
  have hs := mul_le_mul_of_nonneg_right hx.slopes.1
    (show 0 ≤ x-z by linarith [hx.first])
  have ht := mul_le_mul_of_nonneg_right hx.slopes.2
    (show 0 ≤ x-z by linarith [hx.first])
  have hu := mul_le_mul_of_nonneg_left (show x-z ≤ 4.2 by linarith [hx.last])
    (show 0 ≤ slope z by linarith [hx.slopes.1])
  unfold w d h
  refine ⟨?_,?_,?_,?_⟩
  · have hh : slope z ≥ 0.2828 := by unfold slope;linarith [hx.low]
    linarith only [hx.low,hx.last,mul_le_mul_of_nonneg_right hh
      (show 0 ≤ x-z by linarith [hx.first])]
  · linarith only [hx.high,ht,hx.first]
  · unfold slope at hu
    unfold slope
    linarith only [hx.high,hu]
  linarith only [hx.low,hs,hx.first]

theorem Window.order (hx : Window z x) :
    x ≤ cut z x ∧ cut z x ≤ h z x ∧ h z x ≤ d z ∧ (h z x-cut z x)*w z x ≤ 2.125 := by
  obtain ⟨_,_,hl,hu⟩ := hx.gap
  have hp : 0 < w z x := by linarith
  have hh : w z x=d z-h z x := rfl
  have he : cut z x = d z-w z x/2-2.125/w z x := by unfold cut;linarith only [hh]
  have hk : (h z x-cut z x)*w z x = 2.125-(w z x)^2/2 := by
    rw [he,show h z x = d z-w z x by linarith only [hh]]
    field_simp;ring
  refine ⟨?_,?_,by linarith,by linarith only [hk,sq_nonneg (w z x)]⟩
  · rw [he,le_sub_comm,div_le_iff₀ hp]
    have hs : 3.73 ≤ d z-x := by unfold d;linarith [hx.last]
    linarith only [mul_le_mul_of_nonneg_right hs hp.le,hl,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hp
  linarith only [hk,pow_le_pow_left₀ hp.le hu 2]

theorem Window.before (hx : Window z x) (hx' : x ≤ right z) :
    3 ≤ h z x-x ∧ 0.81 ≤ w z x := by
  have hq : x-z ≤ 3.748 := by unfold right at hx';linarith [(radius hx.low hx.high).2]
  have ht := mul_le_mul_of_nonneg_left hq (show 0 ≤ slope z by linarith [hx.slopes.1])
  have hu : 0.81 ≤ w z x := by
    unfold w d h slope
    unfold slope at ht
    linarith [hx.high]
  refine ⟨?_,hu⟩
  have r : R z ≤ 3.446+0.032*(z-7.30) := by
    unfold R
    rw [←le_sub_iff_add_le',sqrt_le_left (by linarith [hx.low])]
    linarith only [hx.low,mul_nonneg (sub_nonneg.mpr hx.low) (sub_nonneg.mpr hx.high.le)]
  have hs := mul_le_mul_of_nonneg_right hx.slopes.1
    (show 0 ≤ x-z by linarith [hx.first])
  unfold h
  unfold right at hx'
  linarith [hx.low]

#print axioms Window.order
#print axioms Window.before
end AppendixE.End.Ref.Mid
