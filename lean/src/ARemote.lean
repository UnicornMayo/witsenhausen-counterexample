import APrice
import AElement

noncomputable section
namespace AppendixA
open AppendixC.Source AppendixC.Source.Book
set_option maxHeartbeats 1000000

lemma price_floor {A : Bool} {z ξ x L : ℝ} (hc : L ≤ siteCap z x)
    (ht : ∀ t, 0 ≤ t → t ≤ extent A → L ≤ localTerm A z ξ t x) : L ≤ price A z ξ x := by
  rcases price_le_iff.mp (le_rfl : price A z ξ x ≤ _) with h|⟨t,hl,hu,h⟩
  · exact hc.trans h
  · exact (ht t hl hu).trans h

theorem one_square (x z : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (x-z)^2/25-0.0016*(x-z+tilt z)^2*100/79 ≤ price true z ξ x := by
  apply price_floor
  · unfold siteCap; linarith [sq_nonneg (x-z+tilt z)]
  intro t ht hu
  change t ≤ 0.46 at hu
  have hb : 0 ≤ coeff t := by
    rcases ht.eq_or_lt with h|h
    · rw [← h]; norm_num [coeff]
    exact (coeff_pos t h hu).le
  have hn := mul_nonneg hb hξ
  unfold coeff at hn
  have hs := sq_nonneg (0.79*t-0.04*|x-z+tilt z|)
  rw [sub_sq,mul_pow (0.04:ℝ),sq_abs] at hs
  simp only [localTerm,↓reduceIte,WA]
  linarith only [hs,hn,mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t]

theorem one_global (x z : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0.0359*(x-z)^2-0.008 ≤ price true z ξ x := by
  have h : |tilt z| ≤ 1.4 := by
    rw [tilt,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  apply le_trans _ (one_square x z hξ)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith only [sq_nonneg (x-z-tilt z),sq_nonneg (x-z),hh]

lemma two_trial (x z : ℝ) {t ξ : ℝ} (_hl : 0 ≤ t) (hu : t ≤ 1.80)
    (hp : 0.11 ≤ ξ) (hq : ξ ≤ 0.34) :
    min (0.11+0.031*(x-z)^2) (0.34+0.04*(|x-z|-t)^2) ≤ localTerm false z ξ t x := by
  have h : |x-z|^2 = (x-z)^2 := sq_abs _
  simp only [localTerm, Bool.false_eq_true, ↓reduceIte,add_zero,WC]
  rcases le_total 0 (1-(1.5-0.5*t)*t^2) with he|he
  · refine (min_le_left _ _).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hp) he,
      mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t,h,
      sq_nonneg (0.18*t-0.04*|x-z|),sq_nonneg (x-z)]
  refine (min_le_right _ _).trans ?_
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) he,
    mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t,h]

theorem two_global (x z : ℝ) {ξ : ℝ} (hp : 0.11 ≤ ξ) (hq : ξ ≤ 0.34) :
    0.11 ≤ price false z ξ x := by
  apply price_floor
  · unfold siteCap; linarith [sq_nonneg (x-z)]
  intro t ht hu
  exact le_trans (le_min (by nlinarith only [sq_nonneg (x-z)])
    (by nlinarith only [sq_nonneg (|x-z|-t)])) (two_trial x z ht hu hp hq)

theorem two_far (x z : ℝ) {ξ : ℝ} (hp : 0.11 ≤ ξ) (hq : ξ ≤ 0.34)
    (hd : 3.5 ≤ |x-z|) : 0.455 ≤ price false z ξ x := by
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.5) hd 2
  rw [sq_abs] at hs
  apply price_floor
  · unfold siteCap; linarith
  intro t ht hu
  change t ≤ 1.80 at hu
  have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.7)
    (show 1.7 ≤ |x-z|-t by linarith) 2
  exact le_trans (le_min (by linarith) (by linarith)) (two_trial x z ht hu hp hq)
theorem two_distant (x z : ℝ) {ξ : ℝ} (hp : 0.11 ≤ ξ) (hq : ξ ≤ 0.34)
    (hd : 4 ≤ |x-z|) : 0.5 ≤ price false z ξ x := by
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hd 2
  rw [sq_abs] at hs
  apply price_floor
  · unfold siteCap; linarith
  intro t ht hu
  change t ≤ 1.80 at hu
  have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.2)
    (show 2.2 ≤ |x-z|-t by linarith) 2
  exact le_trans (le_min (by linarith) (by linarith)) (two_trial x z ht hu hp hq)
#print axioms two_distant
end AppendixA
