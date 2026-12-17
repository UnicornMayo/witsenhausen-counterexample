import MBudgetBase
noncomputable section
namespace MainPaper.Budget
open MeasureTheory
variable {ι : Type} [Fintype ι]
def Feasible (l h : ι → ℝ → ℝ) (ξ : ι → ℝ) :=
  ∃ g : ℝ → ℝ, Measurable g ∧ ∀ i, Integrable (err l h i g) ∧ risk l h i g ≤ ξ i
end MainPaper.Budget
