import MBudgetSpace
import MBudgetFeasible
import MBudgetMean
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}

theorem sum_risk {g : ℝ → ℝ} (hi : ∀ i, Integrable (err l h i g)) (w : ι → ℝ) :
    ∑ i, w i * risk l h i g = ∫ y, ∑ i, w i * err l h i g y := by
  rw [integral_finsetSum univ (fun i _ => (hi i).const_mul (w i))]
  simp only [risk,integral_const_mul]

namespace Data
variable (d : Data l h) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
include d hw

theorem charge_int : Integrable (charge l h w) :=
  integrable_finsetSum univ (fun i _ => (d.int_err i (d.mean_sq hw)).const_mul (w i))

theorem price_le {g : ℝ → ℝ} (hi : ∀ i, Integrable (err l h i g)) :
    price l h w ≤ ∑ i, w i * risk l h i g := by
  rw [sum_risk hi]
  exact integral_mono (d.charge_int hw)
    (integrable_finsetSum univ fun i _ => (hi i).const_mul (w i)) fun y => d.point_min hw y (g y)

theorem price_attained : ∃ g : Space l, price l h w = ∑ i, w i * risk l h i g := by
  refine ⟨(d.mean_sq hw).toLp (mean l h w), ?_⟩
  rw [show price l h w = ∑ i, w i * risk l h i (mean l h w) from
    (sum_risk (fun i => d.int_err i (d.mean_sq hw)) w).symm]
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (d.risk_congr i (d.mean_sq hw).coeFn_toLp.symm)

theorem price_min :
    IsLeast {t : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ i, Integrable (err l h i g)) ∧
      t = ∑ i, w i * risk l h i g} (price l h w) := by
  constructor
  · obtain ⟨g,hg⟩ := d.price_attained hw
    exact ⟨g, (Lp.stronglyMeasurable g).measurable, fun i => d.int_err i (Lp.memLp g), hg⟩
  · rintro _ ⟨g,_,hi,rfl⟩
    exact d.price_le hw hi
end Data
end MainPaper.Budget
