import ALocateCos
import AExp

/-! Degree-eight Taylor bound with explicit, decreasing remainder coefficient. -/
noncomputable section
namespace AppendixA.Locate
open Real Set
set_option maxHeartbeats 1500000

theorem cos_eight (v : ℝ) :
    cos v ≤ 1-v^2/2+v^4/24-v^6/720+v^8/40320 := by
  let f₀ := fun x : ℝ => 1-cos x
  have h₀ (x : ℝ) : 0 ≤ f₀ x := sub_nonneg.mpr (cos_le_one _)
  let f₁ := fun x : ℝ => -1+(x^2/2)+cos x
  let g₁ := fun x : ℝ => x^1/1-sin x
  have h₁ : ∀ x, 0 ≤ f₁ x := by
    refine Exponential.second (g:=g₁) (j:=f₀) ?_ ?_ (by norm_num [f₁]) (by norm_num [g₁]) h₀
    · intro x
      have h := hasDerivAt_id' x
      refine ((((h.pow 2).div_const 2).const_add (-1)).add (hasDerivAt_cos x)).congr_deriv ?_
      simp only [g₁]
      ring
    · intro x
      have h := hasDerivAt_id' x
      refine (((h.pow 1).div_const 1).sub (hasDerivAt_sin x)).congr_deriv ?_
      simp only [f₀]
      ring
  let f₂ := fun x : ℝ => 1+(-(x^2/2)+x^4/24)-cos x
  let g₂ := fun x : ℝ => -(x^1/1)+x^3/6+sin x
  have h₂ : ∀ x, 0 ≤ f₂ x := by
    refine Exponential.second (g:=g₂) (j:=f₁) ?_ ?_ (by norm_num [f₂]) (by norm_num [g₂]) h₁
    · intro x
      have h := hasDerivAt_id' x
      refine ((((((h.pow 2).div_const 2).neg).add ((h.pow 4).div_const 24)).const_add (1)).sub (hasDerivAt_cos x)).congr_deriv ?_
      simp only [g₂]
      ring
    · intro x
      have h := hasDerivAt_id' x
      refine (((((h.pow 1).div_const 1).neg).add ((h.pow 3).div_const 6)).add (hasDerivAt_sin x)).congr_deriv ?_
      simp only [f₁]
      ring
  let f₃ := fun x : ℝ => -1+(x^2/2-x^4/24+x^6/720)+cos x
  let g₃ := fun x : ℝ => x^1/1-x^3/6+x^5/120-sin x
  have h₃ : ∀ x, 0 ≤ f₃ x := by
    refine Exponential.second (g:=g₃) (j:=f₂) ?_ ?_ (by norm_num [f₃]) (by norm_num [g₃]) h₂
    · intro x
      have h := hasDerivAt_id' x
      refine ((((((h.pow 2).div_const 2).sub ((h.pow 4).div_const 24)).add ((h.pow 6).div_const 720)).const_add (-1)).add (hasDerivAt_cos x)).congr_deriv ?_
      simp only [g₃]
      ring
    · intro x
      have h := hasDerivAt_id' x
      refine (((((h.pow 1).div_const 1).sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)).sub (hasDerivAt_sin x)).congr_deriv ?_
      simp only [f₂]
      ring
  let f₄ := fun x : ℝ => 1+(-(x^2/2)+x^4/24-x^6/720+x^8/40320)-cos x
  let g₄ := fun x : ℝ => -(x^1/1)+x^3/6-x^5/120+x^7/5040+sin x
  have h₄ : ∀ x, 0 ≤ f₄ x := by
    refine Exponential.second (g:=g₄) (j:=f₃) ?_ ?_ (by norm_num [f₄]) (by norm_num [g₄]) h₃
    · intro x
      have h := hasDerivAt_id' x
      refine ((((((((h.pow 2).div_const 2).neg).add ((h.pow 4).div_const 24)).sub ((h.pow 6).div_const 720)).add ((h.pow 8).div_const 40320)).const_add (1)).sub (hasDerivAt_cos x)).congr_deriv ?_
      simp only [g₄]
      ring
    · intro x
      have h := hasDerivAt_id' x
      refine (((((((h.pow 1).div_const 1).neg).add ((h.pow 3).div_const 6)).sub ((h.pow 5).div_const 120)).add ((h.pow 7).div_const 5040)).add (hasDerivAt_sin x)).congr_deriv ?_
      simp only [f₃]
      ring
  have h := h₄ v
  unfold f₄ at h
  linarith only [h]

def cosCoeff (t : ℝ) := 0.5-0.375*t+0.0375*t^3-9*t^5/4480

theorem coscoeff_decreasing : StrictAntiOn cosCoeff (Icc 0 1.8) := by
  have h (x : ℝ) : HasDerivAt cosCoeff (-0.375+0.1125*x^2-45*x^4/4480) x := by
    have d := hasDerivAt_id' x
    refine ((((d.const_mul 0.375).const_sub 0.5).add ((d.pow 3).const_mul 0.0375)).sub
      (((d.pow 5).const_mul 9).div_const 4480)).congr_deriv ?_
    ring
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun y _ => (h y).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [(h y).deriv, interior_Icc] at *
  nlinarith [sq_nonneg (y^2),pow_le_pow_left₀ hy.1.le hy.2.le 2]

theorem coscoeff_lower {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.8) : 0.005 < cosCoeff t := by
  refine lt_of_lt_of_le ?_ (coscoeff_decreasing.antitoneOn ⟨ht,hu⟩ ⟨by norm_num,le_rfl⟩ hu)
  norm_num [cosCoeff]

theorem cosine_eight (t : ℝ) :
    t^3 * cosCoeff t ≤ 1-cos (√3*t) - (1.5-0.5*t)*t^2 := by
  have h := cos_eight (√3*t)
  have hp (n : ℕ) : (√3*t)^(2*n) = (3*t^2)^n := by
    rw [pow_mul,mul_pow,sq_sqrt (by norm_num)]
  rw [hp 1,hp 2,hp 3,hp 4] at h
  unfold cosCoeff
  linarith only [h]

#print axioms cosine_eight
#print axioms coscoeff_lower
end AppendixA.Locate
