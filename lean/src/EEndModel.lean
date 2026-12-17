import EEndStiffness
import EEndRemoval

/-! Denominator positivity at every group of the reference construction,
and the centered minimization formula independent of the final bound. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Set
set_option maxHeartbeats 2300000

theorem denominator_next {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 35) :
    0 < stiffness (N z) := by
  rcases lt_or_ge z 7.30 with h|h
  · have hy : N z ≤ 26 := by
      apply left_strict.le_iff_le.mp
      rw [step]
      unfold right left
      linarith [upper z (by linarith) (by linarith),upper (-26) (by norm_num) (by norm_num)]
    have hY : |N z| ≤ 26 := by rw [abs_le];exact ⟨by linarith [gap_lower z],hy⟩
    linarith [stiffness26 hY]
  linarith [(coeff_full h hu).1]

theorem denominators {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 26) :
    0 < stiffness z ∧ 0 < stiffness (N z) ∧ 0 < stiffness (N (N z)) ∧
      0 < 1.04+alpha (-N (N (N z))) := by
  have hz : |z| ≤ 26 := by rwa [abs_of_nonneg hl]
  have h₂ := coeff_signs (show 7.30 ≤ N (N z) by linarith [gap_lower z,gap_lower (N z)])
    (top₂ (top₁ hu))
  exact ⟨by linarith [stiffness26 hz],denominator_next hl (by linarith),
    denominator_next (by linarith [gap_lower z]) (top₁ hu),by linarith [h₂.2.1]⟩

def running (c z x h : ℝ) := c*h^2 - 0.08*(x-z)*h
def centeredFit (c z x : ℝ) := 0.04*(x-b z)/c

theorem centeredFit_zero (c z : ℝ) :
    (∫ x, centeredFit c z x ∂group z) = 0 := by
  unfold centeredFit
  rw [integral_div,integral_const_mul,
    integral_sub (int_group z continuous_id') (integrable_const _),integral_const,smul_eq_mul]
  change 0.04*((∫ x, x ∂group z)-M z*b z)/c = 0
  rw [b,mul_div_cancel₀ _ (m_pos _).ne',sub_self,mul_zero,zero_div]

theorem running_min {c z : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hi : Integrable h (group z)) (hm : (∫ x, h x ∂group z) = 0)
    (hj : Integrable (fun x => running c z x (h x)) (group z)) :
    (∫ x, running c z x (centeredFit c z x) ∂group z) ≤
      ∫ x, running c z x (h x) ∂group z := by
  let k := centeredFit c z
  let p := 0.08*(b z-z)
  have hk : Integrable k (group z) := int_group z (by unfold k centeredFit;fun_prop)
  have hq : Integrable (fun x => running c z x (k x)) (group z) :=
    int_group z (by unfold running k centeredFit;fun_prop)
  have hz : (∫ x, k x ∂group z)=0 := centeredFit_zero c z
  have hp : Integrable (fun x => p*(h x-k x)) (group z) := (hi.sub hk).const_mul p
  apply le_trans (b:=(∫ x, running c z x (h x) + p*(h x-k x) ∂group z))
  · apply integral_mono hq (hj.add hp)
    intro x
    have he : running c z x (h x)+p*(h x-k x) - running c z x (k x) =
        c*(h x-k x)^2 := by
      unfold running p k centeredFit
      field_simp
      ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hc.le (sq_nonneg (h x-k x)))
  rw [integral_add hj hp,integral_const_mul,integral_sub hi hk,hm,hz]
  simp

#print axioms denominators
#print axioms centeredFit_zero
#print axioms running_min
end AppendixE.End.Ref
