import XRiskSite

namespace WitsExt.Site
open Set

/-- On the punctured displacement interval it suffices for b to be
bounded in absolute value and J to be bounded above. The prescribed
value of the price at zero is handled separately, including T = 0. -/
theorem finite_weighted_bounded {P : Data} {b J : ℝ → ℝ} {B K : ℝ}
    (hW : P.W = weightedW P.a b J)
    (hb : ∀ t ∈ Ioc (0 : ℝ) P.T, |b t| ≤ B)
    (hJ : ∀ t ∈ Ioc (0 : ℝ) P.T, J t ≤ K) (ξ : ℝ) : P.FiniteAt ξ := by
  refine ⟨min ξ (-(B * |ξ|) - |K| * P.T^2), ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  change min ξ _ ≤ P.W t ξ
  rw [hW,weightedW]
  split
  · exact min_le_left _ _
  next h =>
    have hp : t ∈ Ioc (0 : ℝ) P.T := ⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2⟩
    have h₁ : -(B * |ξ|) ≤ b t * ξ := by
      refine (abs_le.mp ?_).1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb t hp) (abs_nonneg _)
    have h₂ : -(|K| * P.T^2) ≤ (1 + P.a - J t) * t^2 := by
      have hj := (hJ t hp).trans (le_abs_self K)
      have ha : -|K| ≤ 1 + P.a - J t := by linarith only [hj,P.positive]
      rw [← neg_mul]
      exact (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ht.1 ht.2 2)
        (neg_nonpos.mpr (abs_nonneg K))).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    exact (min_le_right _ _).trans (by rw [sub_eq_add_neg]; exact add_le_add h₁ h₂)
#print axioms finite_weighted_bounded
end WitsExt.Site
