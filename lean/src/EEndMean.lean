import EEndShape
import EPrice

/-! The conditional state mean of the exact reference group lies in
the strip used by the switch and endpoint estimates. -/
noncomputable section
namespace AppendixE.End.Ref.Shape
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2400000

theorem normalize (z : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂group z) = AppendixD.Switch.γ (c z)*w z*
      ∫ y in (-1:ℝ)..1, f (c z-w z*y)*Tilt.W (q z) (t z) 0 y := by
  have hp : 0 < w z := by unfold w;linarith [width_bound z]
  rw [group,←(ends z).1,←(ends z).2,tilted_integral _ _ hp,mul_assoc]
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=(-1:ℝ)) (b:=1)
    (fun x => f (c z-x)*AppendixD.Trunc.w (1/25) (c z/25) x) (w z)
  rw [mul_neg_one,mul_one,smul_eq_mul] at h
  rw [←h]
  congr 3
  funext x
  unfold AppendixD.Trunc.w Tilt.W t q
  rw [pow_zero,one_mul]
  ring_nf

theorem mean (z : ℝ) :
    b z = c z-w z*Tilt.A (q z) (t z) 0 := by
  let f := Tilt.W (q z) (t z) 0
  have h₁ : IntervalIntegrable (fun x => x*f x) volume (-1) 1 :=
    (continuous_id'.mul (Tilt.cont _ _ _)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable f volume (-1) 1 := (Tilt.cont _ _ _).intervalIntegrable _ _
  have hm : M z = AppendixD.Switch.γ (c z)*w z*Tilt.I (q z) (t z) 0 := by
    have hh := normalize z (fun _ => (1:ℝ))
    simpa only [integral_const,smul_eq_mul,mul_one,one_mul,M,Tilt.I] using hh
  rw [b,div_eq_iff (m_pos _).ne',hm,normalize]
  change AppendixD.Switch.γ (c z)*w z*(∫ y in (-1:ℝ)..1, (c z-w z*y)*f y) = _
  simp_rw [sub_mul,mul_assoc (w z) _ (f _)]
  rw [intervalIntegral.integral_sub (h₂.const_mul _) (h₁.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change AppendixD.Switch.γ (c z)*w z*(c z*Tilt.I (q z) (t z) 0-w z*Tilt.L (q z) (t z) 0) = _
  rw [Tilt.coeff]
  ring

theorem center_aux {z : ℝ} (hz : |z| ≤ 26) (hl : 0 ≤ z) :
    0.095*(15+4*t z^2/3) ≤ q z*(1+ρ z)*(4.41+t z^2/9) ∧
    q z*(1+ρ z)*(5+t z^2/7) ≤ 0.149*(3*(5+t z^2/7)+t z^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := bounds_q hz
  obtain ⟨_,h₄,h₅,h₆⟩ := bounds_t hz hl
  obtain ⟨hr,hs⟩ := bounds_ρ hz
  have ht : 0 ≤ Z z := by unfold Z;positivity
  have hu : Z z ≤ 27.04 := by unfold Z;linarith [pow_le_pow_left₀ hl (abs_le.mp hz).2 2]
  have hq : 0 ≤ q z := by unfold q;positivity
  constructor
  · have hd : 0 ≤ 0.095*4/3-q z/9 := by linarith
    have he : q z*(0.095*4/3-q z/9) ≤ 0.0361 := by
      linarith only [sq_nonneg (q z-0.57)]
    have h₇ := mul_le_mul_of_nonneg_left h₅ hd
    have h₈ := mul_le_mul_of_nonneg_left he ht
    have h₉ := mul_nonneg (mul_nonneg hq (show 0 ≤ ρ z by linarith))
      (show 0 ≤ 4.41+t z^2/9 by positivity)
    linarith only [h₁,h₇,h₈,h₉,hu]
  have h₇ : q z*(1+ρ z) ≤ 0.149*3+0.008*Z z := by
    linarith only [h₂,ht,mul_le_mul_of_nonneg_left hs hq]
  have h₈ : 0.434*Z z ≤ t z^2 := by
    linarith only [h₄,mul_le_mul_of_nonneg_right (by linarith : 0.434 ≤ q z) ht]
  linarith only [mul_le_mul_of_nonneg_right h₇ (show 0 ≤ 5+t z^2/7 by positivity),
    h₈,mul_le_mul_of_nonneg_right h₆ ht,ht]

theorem positive_mean {z : ℝ} (hl : 0 ≤ z) (hz : |z| ≤ 26) :
    AppendixE.Tilt.Centered z (b z) := by
  obtain ⟨hr,hs⟩ := bounds_ρ hz
  obtain ⟨_,_,hw,hv⟩ := sizes hz
  obtain ⟨ht,_,_,hu⟩ := bounds_t hz hl
  have hq : 0 ≤ q z := by unfold q;positivity
  have hb := (bounds_q hz).2.2
  obtain ⟨h₁,h₂⟩ := Tilt.bounds ht hu hq hb
  obtain ⟨h₃,h₄⟩ := center_aux hz hl
  have hp : 0 ≤ w z := by linarith
  have he : w z*t z = q z*(1+ρ z)*z := by unfold t q;rw [(decompose z).1];ring
  have h₅ : 0.095*z ≤ w z*Tilt.A (q z) (t z) 0 := by
    apply le_of_mul_le_mul_right _ (show 0 < 15+4*t z^2/3 by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_right h₃ hl,
      congrArg (fun x => x*(4.41+t z^2/9)) he]
  have h₆ : w z*Tilt.A (q z) (t z) 0 ≤ 0.149*z := by
    apply le_of_mul_le_mul_right _ (show 0 < 3*(5+t z^2/7)+t z^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₂ hp,mul_le_mul_of_nonneg_right h₄ hl,
      congrArg (fun x => x*(5+t z^2/7)) he]
  have ha : 0.08*z ≤ z-b z := by
    rw [mean,(decompose z).1];linarith only [h₅,mul_le_mul_of_nonneg_right hs hl]
  have hh : z-b z ≤ 0.14*z := by
    rw [mean,(decompose z).1];linarith only [h₆,mul_le_mul_of_nonneg_right hr hl]
  have hi : z-b z ≤ 2.91 := by
    rcases _root_.le_total z 18 with h|h
    · linarith
    rw [mean,(decompose z).1]
    linarith only [h,mul_le_mul_of_nonneg_right hr hl,hv,mul_le_mul_of_nonneg_left (Tilt.cap ht hu hq hb) hp]
  exact ⟨abs_le.mpr ⟨by linarith,hi⟩,(min_le_left _ _).trans ha,hh.trans (le_max_right _ _)⟩

theorem centered {z : ℝ} (hz : |z| ≤ 26) : AppendixE.Tilt.Centered z (b z) := by
  rcases _root_.le_total 0 z with h|h
  · exact positive_mean h hz
  have hh := (positive_mean (neg_nonneg.mpr h) (by rwa [abs_neg])).mirror
  rwa [neg_neg,neg_b,neg_neg] at hh

#print axioms centered
end AppendixE.End.Ref.Shape
