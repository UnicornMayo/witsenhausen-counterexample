import MBridgeBinaryBSechShape

/-! Center the observations at the midpoint, then rescale u = d y.
The Jacobian cancels one power of the separation. -/
noncomputable section
namespace AppendixB.Sech
open Real MeasureTheory Weight AppendixA

private theorem midpoint {d : ℝ} (hd : 0 < d) (L y : ℝ) :
    d^2 / ((exp L * phi (y+d/2))⁻¹ + (phi (y+d/2-d))⁻¹) =
    (d^2/2 * exp (L/2) * phi (d/2)) * integrand psi d L (d*y) := by
  let C := exp (L/2) * phi (d/2) * exp (-y^2/2)
  let t := (d*y-L)/2
  have hl : exp L * phi (y+d/2) = C * exp (-t) := by
    unfold C t phi
    simp only [← mul_div_assoc,div_mul_eq_mul_div,← exp_add]
    congr 2
    ring
  have hr : phi (y+d/2-d) = C * exp t := by
    unfold C t phi
    simp only [← mul_div_assoc,div_mul_eq_mul_div,← exp_add]
    congr 2
    ring
  have he : (exp L * phi (y+d/2))⁻¹ + (phi (y+d/2-d))⁻¹ = 2 * cosh t * C⁻¹ := by
    simp only [hl,hr,mul_inv_rev,cosh_eq,exp_neg,inv_inv]
    ring
  rw [he,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_inv_rev,integrand,psi,
      show -(d*y)^2/(2*d^2) = -y^2/2 by field_simp]
  unfold C t
  ring

theorem formula {d : ℝ} (hd : 0 < d) (L : ℝ) :
    PairSupport.f d L = 1/2 * d * exp (L/2) * phi (d/2) * Z psi d L := by
  rw [PairSupport.f,pair,← integral_add_right_eq_self
    (fun x => d^2 / ((exp L*phi x)⁻¹ + (phi (x-d))⁻¹)) (d/2)]
  simp_rw [midpoint hd]
  rw [integral_const_mul,Measure.integral_comp_mul_left (integrand psi d L) d,
    abs_of_pos (inv_pos.mpr hd),smul_eq_mul,Z]
  field_simp

#print axioms formula
end AppendixB.Sech
