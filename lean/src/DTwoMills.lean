import Mills

/-! The two elementary Mills bounds follow from the cubic-square
estimates by two polynomial comparisons with positive coefficients. -/
noncomputable section
namespace AppendixD
open NormalTail
set_option maxHeartbeats 1500000

theorem two_mills_strict {x : ℝ} (hx : 0 < x) :
    x*(x^2+5)*φ x < (x^4+6*x^2+3)*Q x ∧ x*(x^2+3)*Q x < (x^2+2)*φ x := by
  have hφ := phi_pos x
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ Cubic.A x by unfold Cubic.A; positivity)
    have h := mul_le_mul_of_nonneg_left (Cubic.lower x)
      (show 0 ≤ x^4+6*x^2+3 by positivity)
    unfold Cubic.A Cubic.B at *
    linarith only [h,mul_pos (show 0 < 216+16*x by positivity) hφ]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ Cubic.C x by unfold Cubic.C; positivity)
    have h := mul_le_mul_of_nonneg_left (Cubic.upper x)
      (show 0 ≤ x*(x^2+3) by positivity)
    unfold Cubic.C Cubic.D at *
    linarith only [h,mul_pos (show 0 < 252+144*x+36*x^2+6*x^3 by positivity) hφ]

theorem two_mills {x : ℝ} (hx : 0 < x) :
    x*(x^2+5)*φ x ≤ (x^4+6*x^2+3)*Q x ∧ x*(x^2+3)*Q x ≤ (x^2+2)*φ x :=
  ⟨(two_mills_strict hx).1.le,(two_mills_strict hx).2.le⟩

#print axioms two_mills_strict
#print axioms two_mills
end AppendixD
