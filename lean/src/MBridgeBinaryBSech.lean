import MBridgeBinaryBSechFormula
import MBridgeBinaryBWeight

/-! Changing the relative weight in the unmasked binary Gaussian test. -/
noncomputable section
namespace AppendixB.Sech
open Real AppendixA

theorem weight_change {d : ℝ} (hd : 0 < d) (L : ℝ) :
    exp (L/2 - L^2/(2*(d^2+4))) * pair (fun _ => 1) d ≤ pair (fun _ => exp L) d := by
  have hz := Weight.change (by norm_num : (0:ℝ) < 1/4) hd psi_pos psi_even
    log_deriv first_deriv curvature (integrable hd L)
  rw [show (1:ℝ)/(1/4) = 4 by norm_num] at hz
  have he := formula hd 0
  simp only [PairSupport.f,exp_zero,zero_div,mul_one] at he
  rw [he,← PairSupport.f,formula hd,
    show L/2 - L^2/(2*(d^2+4)) = L/2 + (-L^2/(2*(d^2+4))) by ring,exp_add]
  have hp := phi_pos (d/2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity :
    0 ≤ 1/2 * d * exp (L/2) * phi (d/2)))
  exact le_of_eq (by ring)

#print axioms weight_change
end AppendixB.Sech
