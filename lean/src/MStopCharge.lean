import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The integrated charge in the affine stopping bound, and the first
moment needed to integrate its affine term. -/
namespace MainPaper.Stop
open MeasureTheory

variable {H : Measure ℝ} [IsFiniteMeasure H] {w : ℝ → ℝ} {α k r : ℝ}

private theorem weight_int (hw : Measurable w) (hb : ∀ᵐ x ∂H, 0 ≤ w x ∧ w x ≤ α) :
    Integrable w H :=
  (integrable_const α).mono_nonneg hw.aestronglyMeasurable
    (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2)

theorem charge (hα : 0 < α) (hk : 0 < k) (hr : 0 ≤ r) (hw : Measurable w)
    (hb : ∀ᵐ x ∂H, 0 ≤ w x ∧ w x ≤ α) (hm : (∫ x, w x ∂H) ≤ α*k) :
    Integrable (fun x => w x*r/(α*k)) H ∧ (∫ x, w x*r/(α*k) ∂H) ≤ r := by
  refine ⟨((weight_int hw hb).mul_const r).div_const _, ?_⟩
  rw [integral_div, integral_mul_const, div_le_iff₀ (mul_pos hα hk), mul_comm r]
  exact mul_le_mul_of_nonneg_right hm hr

theorem affine_int (hw : Measurable w) (hb : ∀ᵐ x ∂H, 0 ≤ w x ∧ w x ≤ α)
    (hx : Integrable id H) (a p h : ℝ) :
    Integrable (fun x => p + w x*(h-x) - (w x)^2/(4*a)) H := by
  have hn : ∀ᵐ x ∂H, ‖w x‖ ≤ α := hb.mono fun _ h ↦ by
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hl := ((integrable_const h).sub hx).bdd_mul hw.aestronglyMeasurable hn
  have hq := (weight_int hw hb).bdd_mul hw.aestronglyMeasurable hn
  simp only [sq]
  exact ((integrable_const p).add hl).sub (hq.div_const _)

#print axioms MainPaper.Stop.charge
#print axioms MainPaper.Stop.affine_int
end MainPaper.Stop
