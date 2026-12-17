import MCarryShift
import MOrderedGroups
import MBudgetSpace
import FBridge

/-! Transport of the action law and the exact saving from refitting.
The change in the weighted residual is a pointwise identity. -/
noncomputable section
namespace MainPaper.Carry

open MeasureTheory AppendixA AppendixF MainPaper.Ordered
set_option maxHeartbeats 1700000

variable (D : Shift) {T : ℝ → ℝ}

theorem Shift.mul_int {f : ℝ → ℝ} (hi : Integrable f R) :
    Integrable (fun u ↦ D.w u * f u) R := by
  obtain ⟨C,hC⟩ := D.bounded
  refine hi.bdd_mul D.meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_) (c := C)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.nonneg u)]
  exact hC u

theorem Shift.integral_inv {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ u, f (D.v.symm u) ∂R) = ∫ u, D.w u * f u ∂R := by
  rw [← integral_map D.v.symm.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    D.map_inv, integral_withDensity_eq_integral_toReal_smul D.meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.nonneg _), smul_eq_mul]

theorem Shift.integrable_inv {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f R) :
    Integrable (f ∘ D.v.symm) R := by
  rw [← integrable_map_measure hf.aestronglyMeasurable D.v.symm.continuous.measurable.aemeasurable,
    D.map_inv, integrable_withDensity_iff_integrable_smul' D.meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.nonneg _), smul_eq_mul]
  exact D.mul_int hi

theorem moved_sq (hT : Measurable T) (h₂ : MemLp T 2 R) : MemLp (T ∘ D.v.symm) 2 R :=
  (memLp_two_iff_integrable_sq (hT.comp D.v.symm.continuous.measurable).aestronglyMeasurable).mpr
    (D.integrable_inv (hT.pow_const 2) h₂.integrable_sq)

theorem moved_moment (hT : Measurable T) (h₂ : MemLp T 2 R) :
    Integrable (fun s ↦ s^2) (R.map (T ∘ D.v.symm)) :=
  (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
    (hT.comp D.v.symm.continuous.measurable).aemeasurable).mpr (moved_sq D hT h₂).integrable_sq

theorem law_ne (hT : Measurable T) : R.map T ≠ 0 :=
  (Measure.map_ne_zero_iff hT.aemeasurable).mpr (IsProbabilityMeasure.ne_zero R)

theorem moved_ne (hT : Measurable T) : R.map (T ∘ D.v.symm) ≠ 0 :=
  law_ne (hT.comp D.v.symm.continuous.measurable)

theorem law_difference (hT : Measurable T) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f (R.map T)) :
    (∫ u, (D.w u-1) * f (T u) ∂R) = (∫ s, f s ∂(R.map (T ∘ D.v.symm))) -
      ∫ s, f s ∂(R.map T) := by
  have ht : Integrable (fun u ↦ f (T u)) R := hi.comp_measurable hT
  simp only [sub_mul, one_mul]
  rw [integral_sub (D.mul_int ht) ht, integral_map hT.aemeasurable hf.aestronglyMeasurable,
    integral_map (hT.comp D.v.symm.continuous.measurable).aemeasurable hf.aestronglyMeasurable]
  exact congrArg (fun x ↦ x - ∫ u, f (T u) ∂R) (D.integral_inv (hf.comp hT)).symm

def Uchange (D : Shift) (T : ℝ → ℝ) (y : ℝ) :=
  ∫ u, (D.w u-1) * ((T u - Mix.g (R.map T) y) * phi (y-T u)) ∂R

private theorem kernel_int (μ : Measure ℝ) [IsFiniteMeasure μ] (a y : ℝ) :
    Integrable (fun s ↦ (s-a)*phi (y-s)) μ := by
  refine ((Mix.q_int μ y).sub ((AppendixD.Bayes.lk_int measurable_id y).const_mul a)).congr ?_
  refine ae_of_all _ fun s ↦ ?_
  simp only [Pi.sub_apply, AppendixD.Bayes.lk, id_eq]
  ring

theorem Uchange_eq (hT : Measurable T) (y : ℝ) :
    Uchange D T y = Mix.p (R.map (T ∘ D.v.symm)) y *
      (Mix.g (R.map (T ∘ D.v.symm)) y - Mix.g (R.map T) y) := by
  have hm : Measurable (fun s ↦ (s - Mix.g (R.map T) y)*phi (y-s)) := by
    unfold phi
    fun_prop
  rw [Uchange, law_difference D hT hm (kernel_int _ _ _), Mix.kernel_integral,
    Mix.kernel_integral, ← Mix.g_mul (law_ne hT), ← Mix.g_mul (moved_ne D hT)]
  ring

theorem Uchange_signed (hT : Measurable T) (y : ℝ) :
    Uchange D T y = Mix.signedU (R.map T)
      ((R.map (T ∘ D.v.symm)).toSignedMeasure - (R.map T).toSignedMeasure) y := by
  have hμ := law_ne hT
  have hν := moved_ne D hT
  rw [Uchange_eq D hT, Mix.difference_identity hμ,
    (Mix.ratio_deriv hμ hν y).deriv, Mix.u, add_sub_cancel]
  have hp := (Mix.p_pos hμ y).ne'
  field_simp

private theorem saving_eq (hT : Measurable T) (y : ℝ) :
    (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y =
      Mix.p (R.map T) y * (deriv (Mix.u (R.map T) (R.map (T ∘ D.v.symm))) y)^2 /
        (1 + Mix.u (R.map T) (R.map (T ∘ D.v.symm)) y) := by
  have hp := (Mix.p_pos (law_ne hT) y).ne'
  have hq := (Mix.p_pos (moved_ne D hT) y).ne'
  rw [Uchange_signed D hT, Mix.difference_identity (law_ne hT), Mix.u, add_sub_cancel]
  field_simp

theorem saving_int (hT : Measurable T) (h₂ : MemLp T 2 R) :
    Integrable (fun y ↦ (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y) volume := by
  simp_rw [saving_eq D hT]
  exact Mix.refit_int (law_ne hT) (moved_ne D hT) (moved_moment D hT h₂)

theorem refitting (hT : Measurable T) (h₂ : MemLp T 2 R) :
    (∫ s, risk (Mix.g (R.map T)) s ∂(R.map (T ∘ D.v.symm))) =
      GaRisk (R.map (T ∘ D.v.symm)) + ∫ y, (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y := by
  simp_rw [saving_eq D hT]
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact Mix.refit (law_ne hT) (moved_ne D hT) (moved_moment D hT h₂)

#print axioms MainPaper.Carry.moved_sq
#print axioms MainPaper.Carry.Uchange_eq
#print axioms MainPaper.Carry.Uchange_signed
#print axioms MainPaper.Carry.saving_int
#print axioms MainPaper.Carry.refitting
end MainPaper.Carry
