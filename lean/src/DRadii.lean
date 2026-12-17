import DOrder
noncomputable section
namespace AppendixD
open AppendixA Real
set_option maxHeartbeats 1000000
variable {g : ℝ → ℝ} {m n x s t P h k d : ℝ}

theorem radius_fit (hg : Estimator g) (hm : Accurate g m) (hp : risk g n ≤ P)
    (hu : P ≤ 0.17) (hs : Minimum g x s) (ha : |s-m| ≤ 0.59)
    (hd : |x-n|+|x-m| ≤ 8.06) : |x-m| < 4.75 ∧ Radii.fits P |x-n| |x-m| := by
  have hb := (movement hg hm.stat ha (x:=x)).trans (hs n)
  unfold cost at hb
  have h₁ : Radii.fits P |x-n| (min |x-m| (19/4)) := by
    unfold Radii.fits
    rw [sq_abs,show (19:ℝ)/4 = 4.75 by norm_num]
    linarith only [hb,hp]
  have hc := Radii.cap (abs_nonneg (x-n)) (by linarith) (by linarith) h₁
  rw [min_eq_left hc.le] at h₁
  exact ⟨by linarith,h₁⟩

def radius (P d : ℝ) := √(600*d^2-625*P)-24*d

theorem radius_le (hh : 0 ≤ h) (hk : 0 ≤ k) (hf : Radii.fits P h k) :
    radius P (h+k) ≤ h := by
  unfold Radii.fits at hf
  unfold radius
  rw [sub_le_iff_le_add]
  exact sqrt_le_iff.mpr ⟨by linarith,by linarith only [hf]⟩

theorem radius_growth {e : ℝ} (hp : 0 ≤ P) (hq : P ≤ 0.17)
    (hl : 5.10 ≤ d) (hu : d < e) :
    radius P d < radius P e ∧ d-radius P d < e-radius P e := by
  have hb (y : ℝ) (hy : 5.10 ≤ y) :
      24*y < √(600*y^2-625*P) ∧ √(600*y^2-625*P) < 25*y := by
    have h : 5.10^2 ≤ y^2 := pow_le_pow_left₀ (by norm_num) hy 2
    constructor
    · exact lt_sqrt_of_sq_lt (by linarith)
    exact sqrt_lt' (by linarith) |>.mpr (by linarith)
  obtain ⟨ha,hb'⟩ := hb d hl
  obtain ⟨hc,hd⟩ := hb e (by linarith)
  have hx := sq_sqrt (by nlinarith : 0 ≤ 600*d^2-625*P)
  have hy := sq_sqrt (by nlinarith : 0 ≤ 600*e^2-625*P)
  have hz : 0 < √(600*e^2-625*P)+√(600*d^2-625*P) := by linarith
  unfold radius
  constructor
  · apply lt_of_mul_lt_mul_right _ hz.le
    linarith only [hx,hy,mul_lt_mul_of_pos_right (add_lt_add hb' hd) (sub_pos.mpr hu)]
  apply lt_of_mul_lt_mul_right _ hz.le
  linarith only [hx,hy,mul_lt_mul_of_pos_right (add_lt_add ha hc) (sub_pos.mpr hu)]

theorem midpoint_test (hh : 0 ≤ h) (hf : Radii.fits 0.17 h k)
    (hl : 5.70 ≤ h+k) (hu : h+k ≤ 7.70) : (h+k)/2-0.45 < h := by
  apply Radii.threshold hh (le_refl _) hf (by linarith)
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]

theorem low_jump (hh : 0 ≤ h) (hf : Radii.fits 0.11 h k)
    (hl : 5.70 ≤ h+k) (hs : s ≤ 0.098*h) (ht : t ≤ 0.133*k) :
    0.45*(h+k) < h ∧ 5.03 < h+k-s-t := by
  have hb : 0.45*(h+k) < h := by
    apply Radii.threshold hh (le_refl _) hf (by linarith)
    linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
  exact ⟨hb,by linarith⟩
#print axioms low_jump
#print axioms radius_growth
end AppendixD
