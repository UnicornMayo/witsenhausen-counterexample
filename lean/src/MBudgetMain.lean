import MBudgetPrice
import MBudgetBound
import MBudgetClosed
import MBudgetSeparation
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}

theorem Data.budgets (d : Data l h) (ξ : ι → ℝ) :
    Feasible l h ξ ↔ ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      price l h w ≤ ∑ i, w i * ξ i := by
  constructor
  · rintro ⟨g,_,hg⟩ w hw _
    exact (d.price_le hw (fun i => (hg i).1)).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i).2 (hw i))
  · intro hp
    let A := {x : ι → ℝ | ∃ g : Space l, ∀ i, loss l h i g ≤ x i}
    have hne : A.Nonempty := ⟨fun i => loss l h i 0, 0, fun _ => le_rfl⟩
    have hu : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A := by
      rintro x ⟨g,hg⟩ y hxy
      exact ⟨g,fun i => (hg i).trans (hxy i)⟩
    have ha : ξ ∈ A := by
      apply of_prices (closed_budgets _ d.cont d.convex d.bounded)
        (convex_budgets _ d.convex) hne hu
      intro w hw hn
      obtain ⟨g,hg⟩ := d.price_attained hw
      exact ⟨fun i => loss l h i g, ⟨g,fun _ => le_rfl⟩, hg.symm.le.trans (hp w hw hn)⟩
    obtain ⟨g,hg⟩ := ha
    exact ⟨g,(Lp.stronglyMeasurable g).measurable,fun i => ⟨d.int_err i (Lp.memLp g),hg i⟩⟩

#print axioms Data.price_min
#print axioms Data.budgets
end MainPaper.Budget
