import EEndTilt

/-! Rational comparison for the normalized mean, sufficient to locate
the conditional mean in its physical interval. -/
noncomputable section
namespace AppendixE.End.Tilt
open Real Set
set_option maxHeartbeats 2100000

theorem trunc {t : ℝ} (ht : 0 ≤ t) (hu : t^2 ≤ 16.5) :
    A 0 t 0*(3*(5+t^2/7)+t^2) ≤ t*(5+t^2/7) ∧ A 0 t 1*(5+t^2/9) ≤ t := by
  have h₀ : A 0 t 0*(3+t*A 0 t 1) = t := by have h := zero t 0; norm_num [n] at h; exact h
  have h₁ : A 0 t 1*(5+t*A 0 t 2) = t := by
    have h := zero t 1;norm_num [n] at h;exact h
  have h₂ : A 0 t 2*(7+t*A 0 t 3) = t := by
    have h := zero t 2;norm_num [n] at h;exact h
  have h₃ : A 0 t 3*(9+t*A 0 t 4) = t := by
    have h := zero t 3;norm_num [n] at h;exact h
  have p := zero_nonnegative ht
  have h₂' : 7*A 0 t 2 ≤ t := by
    linarith only [h₂,mul_nonneg (p 2) (mul_nonneg ht (p 3))]
  have h₃' : 9*A 0 t 3 ≤ t := by
    linarith only [h₃,mul_nonneg (p 3) (mul_nonneg ht (p 4))]
  have h₁' : t ≤ A 0 t 1*(5+t^2/7) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂' (mul_nonneg (p 1) ht)]
  have h₂'' : t ≤ 9*A 0 t 2 := by
    have hs : t*A 0 t 3 ≤ 2 := by linarith only [hu,mul_le_mul_of_nonneg_left h₃' ht]
    linarith only [h₂,mul_le_mul_of_nonneg_left hs (p 2)]
  exact ⟨by linarith only [congrArg (fun x => x*(5+t^2/7)) h₀,
    mul_le_mul_of_nonneg_left h₁' (mul_nonneg (p 0) ht)],
    by linarith only [h₁,mul_le_mul_of_nonneg_left h₂'' (mul_nonneg (p 1) ht)]⟩

theorem bounds {t q : ℝ} (ht : 0 ≤ t) (hu : t^2 ≤ 16.5) (hq : 0 ≤ q) (hb : q ≤ 0.59) :
    t*(4.41+t^2/9) ≤ A q t 0*(15+4*t^2/3) ∧
    A q t 0*(3*(5+t^2/7)+t^2) ≤ t*(5+t^2/7) := by
  obtain ⟨h₁,h₂⟩ := trunc ht hu
  refine ⟨?_,(mul_le_mul_of_nonneg_right (compare hq ht 0) (by positivity)).trans h₁⟩
  have hA : A q t 1*(5+t^2/9) ≤ t :=
    (mul_le_mul_of_nonneg_right (compare hq ht 1) (by positivity)).trans h₂
  obtain ⟨ha,hb'⟩ := recurrence q t 0
  norm_num [n] at ha hb'
  have hs : L q t 1*(5+t^2/9) ≤ t*I q t 1 := by
    rw [coeff]
    linarith only [mul_le_mul_of_nonneg_right hA (mass q t 1).le]
  have h₃ : t*(4.41+t^2/9)*I q t 1 ≤ 2*L q t 0*(5+t^2/9) := by
    linarith only [congrArg (fun x => x*(5+t^2/9)) ha,mul_le_mul_of_nonneg_left hs hq,
      mul_le_mul_of_nonneg_right hb (mul_nonneg ht (mass q t 1).le)]
  have h₄ : 2*I q t 0*(5+t^2/9) ≤ (15+4*t^2/3)*I q t 1 := by
    linarith only [congrArg (fun x => x*(5+t^2/9)) hb',mul_le_mul_of_nonneg_left hs ht,
      mul_nonneg (mul_nonneg hq (variance q t 1)) (show 0 ≤ 5+t^2/9 by positivity)]
  rw [coeff] at h₃
  have hp := mass q t 0
  have hr := mass q t 1
  have h₅ : 0 ≤ A q t 0 := by
    apply nonneg_of_mul_nonneg_left (b:=2*I q t 0*(5+t^2/9))
    · linarith only [h₃,mul_nonneg (show 0 ≤ t*(4.41+t^2/9) by positivity) hr.le]
    positivity
  apply le_of_mul_le_mul_right _ hr
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ h₅]

theorem cap {t q : ℝ} (ht : 0 ≤ t) (hu : t^2 ≤ 16.5) (hq : 0 ≤ q) (hb : q ≤ 0.59) :
    A q t 0 ≤ 0.79 := by
  have hs := (bounds ht hu hq hb).2
  have hh : t ≤ 4.063 := by nlinarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 3*(5+t^2/7)+t^2)
  linarith only [hs,hh,mul_nonneg ht (sq_nonneg (t-4.063)),sq_nonneg (t-4.063),
    mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (t-2))]

#print axioms bounds
#print axioms cap
end AppendixE.End.Tilt
