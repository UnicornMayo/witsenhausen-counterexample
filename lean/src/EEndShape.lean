import EEndTiltBounds

/-! Location and scale of the exact reference interval. -/
noncomputable section
namespace AppendixE.End.Ref.Shape
open MeasureTheory Real Set
set_option maxHeartbeats 2000000

def w (z : ℝ) := width z/2
def c (z : ℝ) := (left z+right z)/2
def m (z : ℝ) := w z-2.244
def ρ (z : ℝ) := (6.8*25/11236) / m z
def q (z : ℝ) := w z^2/25
def Z (z : ℝ) := z^2/25
def t (z : ℝ) := w z*c z/25

theorem ends (z : ℝ) : c z-w z = left z ∧ c z+w z = right z := by
  unfold c w
  constructor <;> linarith [length z]

theorem initial : 1.05 ≤ m 0 ∧ m 0 ≤ 1.051 := by
  have h₁ : 3.294 ≤ R 0 := by
    unfold R;rw [←sub_le_iff_le_add',le_sqrt' (by norm_num)];norm_num
  have h₂ : R 0 ≤ 3.295 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  unfold m w width
  rw [neg_zero]
  constructor <;> linarith

theorem ge (z : ℝ) : m 0 ≤ m z := by
  have hh := width_mono (x:=0) (y:=|z|) (by simp)
  have he : width |z| = width z := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
    rw [abs_of_nonpos hz,width,width,neg_neg,add_comm]
  rw [he] at hh
  unfold m w
  linarith

theorem sizes {z : ℝ} (hz : |z| ≤ 26) :
    1.05 ≤ m z ∧ m z ≤ 1.596 ∧ 3.294 ≤ w z ∧ w z ≤ 3.84 := by
  have hm := initial.1.trans (ge z)
  have h₁ : R 26 ≤ 4.0863 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have h₂ : R (-26) ≤ 3.5934 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have hh : w z ≤ 3.84 := by
    have he : width 26 ≤ 7.68 := by unfold width;linarith
    unfold w
    linarith [width_mono hz]
  exact ⟨hm,by unfold m;linarith,by unfold m at hm;linarith,hh⟩

theorem bounds_ρ {z : ℝ} (hz : |z| ≤ 26) : 0.009 ≤ ρ z ∧ ρ z ≤ 0.015 := by
  obtain ⟨hl,hu,_⟩ := sizes hz
  have hp : 0 < m z := by linarith
  unfold ρ
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem decompose (z : ℝ) :
    c z = (1+ρ z)*z ∧
    m z^2 = 1+6.8^2*25/11236+(25/11236-(ρ z)^2)*z^2 := by
  have hs (x : ℝ) : (R x-2.244)^2 = 1+((x+6.8)*5/106)^2 := by
    rw [R,add_sub_cancel_left,Real.sq_sqrt (by positivity)]
  have he : m z*(c z-z) = 6.8*25/11236*z := by
    unfold m c w left right width
    linarith only [hs z,hs (-z)]
  have hp : 0 < m z := by linarith [initial.1,ge z]
  have hh : c z-z = ρ z*z := by
    unfold ρ
    rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm]
    exact he
  have hi : (m z)^2+(c z-z)^2 = 1+6.8^2*25/11236+25/11236*z^2 := by
    unfold m c w left right width
    linarith only [hs z,hs (-z)]
  rw [hh] at hi
  exact ⟨by linarith only [hh],by linarith only [hi]⟩

theorem bounds_q {z : ℝ} (hz : |z| ≤ 26) :
    0.434+0.005*Z z ≤ q z ∧ q z ≤ 0.435+0.007*Z z ∧ q z ≤ 0.59 := by
  obtain ⟨hl,hu,h₁,h₂⟩ := sizes hz
  obtain ⟨ha,hb⟩ := bounds_ρ hz
  have hc : 0.00199*z^2 ≤ (m z)^2-(m 0)^2 := by
    linarith only [(decompose z).2,(decompose 0).2,sq_nonneg z,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ ρ z) hb 2) (sq_nonneg z)]
  have hd : (m z)^2-(m 0)^2 ≤ (25/11236)*z^2 := by
    linarith only [(decompose z).2,(decompose 0).2,mul_nonneg (sq_nonneg (ρ z)) (sq_nonneg z)]
  have he := mul_le_mul_of_nonneg_left (show m z+m 0 ≤ 2.647 by linarith [initial.2])
    (sub_nonneg.mpr (ge z))
  have hf := mul_le_mul_of_nonneg_left (show 2.1 ≤ m z+m 0 by linarith [initial.1])
    (sub_nonneg.mpr (ge z))
  have hg : 0.434 ≤ q 0 ∧ q 0 ≤ 0.435 := by
    have hi : 3.294 ≤ w 0 := by have h := initial.1;unfold m at h;linarith
    have hj : w 0 ≤ 3.295 := by have h := initial.2;unfold m at h;linarith
    unfold q
    exact ⟨by linarith [pow_le_pow_left₀ (by norm_num) hi 2],
      by linarith [pow_le_pow_left₀ (by linarith : 0 ≤ w 0) hj 2]⟩
  unfold q Z
  unfold q at hg
  unfold m at hc hd he hf
  exact ⟨by linarith only [hc,he,hg.1,sq_nonneg z],by linarith only [hd,hf,hg.2,sq_nonneg z],
    by linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ w z) h₂ 2]⟩

theorem bounds_t {z : ℝ} (hz : |z| ≤ 26) (hl : 0 ≤ z) :
    0 ≤ t z ∧ q z*Z z ≤ t z^2 ∧ t z^2 ≤ 1.031*(q z*Z z) ∧ t z^2 ≤ 16.5 := by
  obtain ⟨_,_,hw,_⟩ := sizes hz
  obtain ⟨h₁,h₂⟩ := bounds_ρ hz
  have hp : 0 ≤ ρ z := by linarith
  have hs : 0 ≤ q z := by unfold q;positivity
  have ht : 0 ≤ Z z := by unfold Z;positivity
  have hq : Z z ≤ 27.04 := by
    unfold Z
    linarith [pow_le_pow_left₀ hl (abs_le.mp hz).2 2]
  have hr : t z^2 = (1+ρ z)^2*(q z*Z z) := by
    unfold t q Z
    rw [(decompose z).1]
    ring
  have hi : (1+ρ z)^2 ≤ 1.031 := by
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+ρ z) (by linarith : 1+ρ z ≤ 1.015) 2]
  have ha : t z^2 ≤ 1.031*(q z*Z z) := by
    rw [hr];exact mul_le_mul_of_nonneg_right hi (by positivity)
  have hw' : 0 ≤ w z := by linarith
  exact ⟨by unfold t;rw [(decompose z).1];positivity,
    by rw [hr];exact le_mul_of_one_le_left (by positivity) (by nlinarith),ha,
    by linarith only [ha,mul_le_mul (bounds_q hz).2.2 hq ht (by norm_num)]⟩

#print axioms bounds_t
end AppendixE.End.Ref.Shape
