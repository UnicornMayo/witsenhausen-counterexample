import MBudgetBinary
import MBudgetExtended
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}

/-- The pointwise minimum as an attained minimum over all real estimates. -/
theorem Data.minimum (d : Data l h) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (y : ℝ) :
    IsLeast (Set.range fun z : ℝ => ∑ i, w i * (l i y * (z - h i y)^2)) (charge l h w y) := by
  refine ⟨⟨mean l h w y,rfl⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact d.point_min hw y z

/-- Lemma 4.2, with extended risk integrals so that no finiteness needs to be imposed. -/
theorem project_binary (d : Data l h) {ξ : ι → ℝ} (hξ : ∀ i, 0 ≤ ξ i) :
    (∃ g : ℝ → ℝ, Measurable g ∧ ∀ i,
      (∫⁻ y, ENNReal.ofReal (err l h i g y)) ≤ ENNReal.ofReal (ξ i)) ↔
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∫ y, charge l h w y) ≤ ∑ i, w i * ξ i :=
  (d.feasible_iff hξ).symm.trans (d.budgets ξ)
#print axioms project_binary
end MainPaper.Budget
