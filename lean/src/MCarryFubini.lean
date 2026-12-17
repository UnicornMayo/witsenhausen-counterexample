import MCarryRows

/-! Integrating the region between the two rank graphs in either order
gives the original fixed-estimator cost difference and the area formula.
No uniform bound on the total variation of T near 0 or 1 is used. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set
set_option maxHeartbeats 2000000
variable {Q T F : ℝ → ℝ} {a : ℝ} (b : Best Q T F a) (D : Shift)

theorem ranks_ae : ∀ᵐ x ∂R, x ∈ U := ae_restrict_mem U_meas
theorem dT_ae (T : ℝ → ℝ) : ∀ᵐ x ∂dT T, x ∈ U := ae_restrict_mem U_meas

namespace Best
include b

theorem both_int (hi : Integrable (cost Q T F a) R)
    (hj : Integrable (cost Q (T ∘ D.v.symm) F a) R) :
    Integrable (Function.uncurry (slice D Q)) (R.prod (dT T)) := by
  apply (integrable_prod_iff (slice_meas D b.meas).aestronglyMeasurable).mpr
  refine ⟨ranks_ae.mono (fun x hx => (b.row D hx).1),?_⟩
  refine ((hj.sub hi).div_const (2*a)).congr ?_
  filter_upwards [ranks_ae] with x hx
  change (cost Q (T ∘ D.v.symm) F a x - cost Q T F a x)/(2*a) =
    ∫ u, ‖slice D Q x u‖ ∂dT T
  rw [(b.row D hx).2,mul_div_cancel_left₀ _ (mul_pos (by norm_num) b.pos).ne']
  apply integral_congr_ae
  filter_upwards [dT_ae T] with u hu
  rw [Real.norm_of_nonneg (slice_pos D b.inc hx hu)]

theorem fixed (hi : Integrable (cost Q T F a) R)
    (hj : Integrable (cost Q (T ∘ D.v.symm) F a) R) :
    Integrable (fun u => area Q (D.v u) u) (dT T) ∧
    (∫ x, cost Q (T ∘ D.v.symm) F a x ∂R) - (∫ x, cost Q T F a x ∂R) =
      2*a * ∫ u, area Q (D.v u) u ∂dT T := by
  have hi₂ := b.both_int D hi hj
  have he : (fun u => ∫ x, slice D Q x u ∂R) =ᵐ[dT T] (fun u => area Q (D.v u) u) :=
    (dT_ae T).mono fun _ hu => slice_area D Q hu
  refine ⟨hi₂.integral_prod_right.congr he, ?_⟩
  rw [←integral_sub hj hi,←integral_congr_ae he,←integral_integral_swap (f:=slice D Q) hi₂,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ranks_ae] with x hx
  exact (b.row D hx).2

theorem jump {u : ℝ} (hu : u ∈ U) :
    2*a * (∫ t in ({u} : Set ℝ), area Q (D.v t) t ∂dT T) =
      2*a * (T u - Function.leftLim T u) * area Q (D.v u) u := by
  rw [MeasureTheory.integral_singleton,atom b.ordered b.right hu,smul_eq_mul,←mul_assoc]

#print axioms fixed
#print axioms jump
end Best
end MainPaper.Carry
