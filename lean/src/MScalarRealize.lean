import MScalarPolicy
import MScalarRepresentation

/-! Passing between the original sender policy and the grouped representation
in Theorem 5.1. The pushforward identity needs only almost-everywhere agreement
on each group. -/
noncomputable section
namespace MainPaper.Scalar
open MeasureTheory Finset

variable {n : ℕ} (θ : Layout n) {S : ℝ → ℝ}

theorem realize (hS : Measurable S) (hsq : ∀ i, MemLp S 2 (θ.state i))
    (hz : ∀ i, θ.z i = ∫ x, S x ∂θ.state i) :
    ∃ V : Shape n, ∀ i, S =ᵐ[θ.state i] action θ V i := by
  have hf (i : Fin n) : ∃ f : ℝ → ℝ, Measurable f ∧ MemLp f 2 ranks ∧
      (∫ u, f u ∂ranks) = 0 ∧ ∀ᵐ x ∂θ.state i, S x = θ.z i + f (rank (θ.state i) x) := by
    have := θ.prob i
    have := θ.diffuse i
    rw [hz i]
    exact rank_representation (θ.state i) hS (hsq i)
  choose f hm h₂ hc he using hf
  exact ⟨⟨f,hm,h₂,hc⟩,he⟩

theorem groups_map (V : Shape n) (he : ∀ i, S =ᵐ[θ.state i] action θ V i) :
    ∑ i ∈ range n, groups θ V i =
      (∑ i : Fin n, ENNReal.ofReal (θ.m i) • θ.state i).map S := by
  have hm : AEMeasurable S (∑ i : Fin n, ENNReal.ofReal (θ.m i) • θ.state i) := by
    rw [← Measure.sum_fintype]
    apply AEMeasurable.sum_measure
    intro i
    have := θ.prob i
    have ha : Measurable (action θ V i) := (byRank_meas θ V i).comp (rank_meas (θ.state i))
    exact (ha.aemeasurable.congr (he i).symm).smul_measure _
  unfold groups
  rw [← sum_fin_eq_sum_range, Measure.map_finset_sum' hm]
  refine sum_congr rfl fun i _ => ?_
  rw [group_action, Measure.map_smul, Measure.map_congr (he i)]

#print axioms realize
#print axioms groups_map
end MainPaper.Scalar
