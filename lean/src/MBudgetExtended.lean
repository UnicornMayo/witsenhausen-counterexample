import MBudgetSpace
import MBudgetFeasible

/-! A finite upper budget in the extended nonnegative reals gives an
integrable error. Conditional targets need only be square integrable
for the sum of the weights, including when that density vanishes. -/
noncomputable section
namespace MainPaper.Budget
open MeasureTheory
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}

theorem Data.feasible_iff (d : Data l h) {ξ : ι → ℝ} (hξ : ∀ i, 0 ≤ ξ i) :
    Feasible l h ξ ↔ ∃ g : ℝ → ℝ, Measurable g ∧ ∀ i,
      (∫⁻ y, ENNReal.ofReal (err l h i g y)) ≤ ENNReal.ofReal (ξ i) := by
  constructor
  · rintro ⟨g,hg,ho⟩
    refine ⟨g,hg,fun i => ?_⟩
    have hn : 0 ≤ᵐ[volume] err l h i g :=
      ae_of_all _ fun y => mul_nonneg (d.pos i y) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (ho i).1 hn]
    exact ENNReal.ofReal_le_ofReal (ho i).2
  rintro ⟨g,hg,ho⟩
  refine ⟨g,hg,fun i => ?_⟩
  let F := fun y => (g y - h i y)^2
  have hn : 0 ≤ᵐ[weighted (l i)] F := ae_of_all _ fun _ => sq_nonneg _
  have hm : AEMeasurable F (weighted (l i)) :=
    (hg.aemeasurable.sub ((d.sq i).mono_measure (d.le i)).aemeasurable).pow_const 2
  have hb : (∫⁻ y, ENNReal.ofReal (F y) ∂weighted (l i)) ≤ ENNReal.ofReal (ξ i) := by
    rw [weighted,lintegral_withDensity_eq_lintegral_mul₀'
      (d.int i).aemeasurable.ennreal_ofReal hm.ennreal_ofReal]
    apply le_trans _ (ho i)
    exact le_of_eq (lintegral_congr (fun y => (ENNReal.ofReal_mul (q:=F y) (d.pos i y)).symm))
  have hi : Integrable F (weighted (l i)) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(weighted_int (d.int i) (d.pos i) F).mp hi, ?_⟩
  rw [d.risk_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.ofReal_le_ofReal_iff (hξ i)] at hb
  exact hb

#print axioms Data.feasible_iff
end MainPaper.Budget
