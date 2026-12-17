import EFitNormalize
import EEndStiffness

noncomputable section
namespace AppendixE.End.Ref

theorem scaled_u {z : ℝ} (hz : |z| ≤ 26) : u z ≤ (k z/0.036)^2 * 0.00591 := by
  rw [Fit.reference_square,div_pow]
  apply (mul_le_mul_of_nonneg_left (Fit.ref_var hz) (sq_nonneg (k z))).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)

#print axioms scaled_u
end AppendixE.End.Ref
