import EFitConcave
import EFitDeriv

noncomputable section
namespace AppendixE.Fit.Scalar
open Real Set Pair
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500

structure Tables (x y w A : ℝ) : Prop where
  lo : Pass x y 0 (R1 x y 0 w)
  hi : Pass x y 1 (R1 x y 1 w)
  rlo : Pass x y 0 A
  rhi : Pass x y 1 A

structure Criteria (d x B w z : ℝ) : Prop where
  third : 0 ≤ F₃ d x B
  zero : 0 ≤ F₂ d x B-0.936*F₃ d x B+w
  first : ∀ t, |t| ≤ 0.39 → 0 ≤ val d t x B -
    (F₀ d x + F₁ d x B*t + F₂ d x B*t^2+F₃ d x B*t^3) +
       ((F₂ d x B-0.936*F₃ d x B+w)/0.855)*t^4
  second : ∀ t, |t| ≤ 0.39 → 0 ≤ val d t x B -
    (F₀ d x + F₁ d x B*t + F₂ d x B*t^2+F₃ d x B*t^3) + z*t^4

theorem Tables.use {x y w A z w' d B : ℝ} (p : Tables x y w A)
    (hx : 2.12 ≤ x) (hy : 2.12 ≤ y) (hu : y ≤ 5) (hd : d=x+y)
    (hw : w ≤ w') (ha : A ≤ z) (hb : B ∈ Icc (0:ℝ) 1) :
    Criteria d x B w' z := by
  subst d
  have hm := sub_nonneg.mpr hb.2
  have hl : 0 ≤ (1-B)*R1 x y 0 w+B*R1 x y 1 w :=
    add_nonneg (mul_nonneg hm p.lo.pos) (mul_nonneg hb.1 p.hi.pos)
  have he : (1-B)*R1 x y 0 w+B*R1 x y 1 w ≤
      (F₂ (x+y) x B-0.936*F₃ (x+y) x B+w')/0.855 := by
    unfold R1 D F₂ F₃
    simp only [show ∀ q : ℝ, q/0.855=q*(200/171) by intro q;ring]
    linarith only [hw,sq_nonneg B]
  have hz := (le_div_iff₀ (by norm_num : 0 < (0.855:ℝ))).mp (hl.trans he)
  rw [zero_mul] at hz
  refine ⟨?_,hz,?_,?_⟩
  · have h₀ := mul_nonneg hm p.lo.third
    have h₁ := mul_nonneg hb.1 p.hi.third
    unfold F₃ at *
    linarith only [h₀,h₁,mul_nonneg hm hb.1]
  · intro t ht
    have h₀ := endpoint hx hy (show (0:ℝ) ∈ Icc 0 1 by norm_num) p.lo (le_trans (le_abs_self _) ht)
    have h₁ := endpoint hx hy (show (1:ℝ) ∈ Icc 0 1 by norm_num) p.hi (le_trans (le_abs_self _) ht)
    have hh := interp hx hu ht hb h₀ h₁
    unfold residual at hh
    linarith only [hh,mul_le_mul_of_nonneg_right he (show 0 ≤ t^4 by positivity)]
  intro t ht
  have h₀ := endpoint hx hy (show (0:ℝ) ∈ Icc 0 1 by norm_num) p.rlo (le_trans (le_abs_self _) ht)
  have h₁ := endpoint hx hy (show (1:ℝ) ∈ Icc 0 1 by norm_num) p.rhi (le_trans (le_abs_self _) ht)
  have hh := interp hx hu ht hb h₀ h₁
  unfold residual at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha (show 0 ≤ t^4 by positivity)]

#print axioms Tables.use
end AppendixE.Fit.Scalar
