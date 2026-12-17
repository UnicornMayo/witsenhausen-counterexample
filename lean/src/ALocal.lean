import AAction
import ARemote
import ACosine
import ATransfer

/-! Cost bounds for the site of every sufficiently low risk center. -/
noncomputable section
namespace AppendixA
open Real AppendixC.Source MeasureTheory
variable {g : ℝ → ℝ} {A : Bool} {m z ξ : ℝ}

theorem Site.remote (hz : Site g m A z ξ) (x : ℝ) :
    -0.01 < price A z ξ x ∧
    (3.5 ≤ |x-z| → 0.34 < price A z ξ x) ∧
    (4 ≤ |x-z| → 0.48 < price A z ξ x) := by
  cases A <;> simp only [Site,Bool.false_eq_true,↓reduceIte] at hz
  · obtain ⟨_,hl,hu,rfl,rfl⟩ := hz
    exact ⟨by linarith [two_global x z hl.le hu],fun h => by linarith [two_far x z hl.le hu h],
      fun h => by linarith [two_distant x z hl.le hu h]⟩
  obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := hz
  have h := one_global x z (mark_nonneg g z)
  rw [← sq_abs] at h
  refine ⟨by linarith [sq_nonneg |x-z|],?_,?_⟩
  · intro hl
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.5) hl 2]
  · intro hl
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hl 2]

theorem Site.shift (hz : Site g m A z ξ) :
    z ∈ Set.uIcc m 0 ∧ |m-z| ≤ 2*|tilt z|/19 ∧ |m-z| ≤ |z|/76 := by
  have ht : |tilt z| ≤ |z|/8 := by
    rw [tilt,abs_le]
    have h := abs_nonneg z
    exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith [neg_le_abs z])),
      max_le (by linarith) (min_le_of_right_le (by linarith [le_abs_self z]))⟩
  cases A <;> simp only [Site,Bool.false_eq_true,↓reduceIte] at hz
  · rw [hz.2.2.2.1,sub_self,abs_zero]
    exact ⟨Set.left_mem_uIcc,by positivity,by positivity⟩
  · exact ⟨hz.2.2.1,hz.2.2.2.2.2.1,by linarith only [ht,hz.2.2.2.2.2.1]⟩

theorem gaussian_translation {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) :
    (∀ y, 0 < denom mask (coeff t) t y) ∧ Integrable (charge (coeff t) t) volume ∧
      loss mask (coeff t) t ≤ 0.001+0.52*t := by
  obtain ⟨hi, hl⟩ := type1_loss t ht hu
  exact ⟨positive_denom ht hu, hi, hl.trans (le_add_of_nonneg_left (by norm_num))⟩

theorem local_bounds (hg : Estimator g) (hl : IsLocalMin (risk g) m) (hp : risk g m ≤ 0.34) :
    ∃ A z ξ, Site g m A z ξ ∧
      (∀ x s, Minimum g x s → |s-z| ≤ 2 → min 0.48 (price A z ξ x) ≤ cost g x s) ∧
      (∀ x, -0.01 < price A z ξ x ∧ (3.5 ≤ |x-z| → 0.34 < price A z ξ x) ∧
        (4 ≤ |x-z| → 0.48 < price A z ξ x)) := by
  obtain ⟨a,w,r,h⟩ := hg.site hl hp
  exact ⟨a,w,r,h,fun _ _ => h.local_bound hg,h.remote⟩
#print axioms local_bounds
#print axioms Site.shift
end AppendixA
