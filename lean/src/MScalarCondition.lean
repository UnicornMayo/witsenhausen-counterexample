import MScalarPolicy
import Mathlib.Probability.ConditionalProbability

/-! Form a comparison layout by conditioning the initial state law on positive-mass groups. -/

noncomputable section
namespace MainPaper.Scalar

open MeasureTheory ProbabilityTheory

variable {n : ℕ} (G : Measure ℝ) [IsFiniteMeasure G] [NullSingletonClass G]
  (hX : MemLp id 2 G) (I : Fin n → Set ℝ) (hp : ∀ i, G (I i) ≠ 0) (z : Fin n → ℝ)

/-- The conditional state laws leave the comparison sites free. -/
def conditionalLayout : Layout n where
  m i := G.real (I i)
  pos i := ENNReal.toReal_pos (hp i) (measure_ne_top _ _)
  state i := ProbabilityTheory.cond G (I i)
  prob i := cond_isProbabilityMeasure (hp i)
  diffuse _ := ⟨fun x ↦ cond_absolutelyContinuous (measure_singleton x)⟩
  sq i := (hX.restrict (I i)).smul_measure (ENNReal.inv_ne_top.mpr (hp i))
  z := z

theorem conditional_mem {S : ℝ → ℝ} (hS : MemLp S 2 G) (i : Fin n) :
    MemLp S 2 ((conditionalLayout G hX I hp z).state i) :=
  (hS.restrict (I i)).smul_measure (ENNReal.inv_ne_top.mpr (hp i))

theorem layout_restrict (i : Fin n) :
    ENNReal.ofReal ((conditionalLayout G hX I hp z).m i) •
      (conditionalLayout G hX I hp z).state i = G.restrict (I i) := by
  change ENNReal.ofReal (G (I i)).toReal • ((G (I i))⁻¹ • G.restrict (I i)) = _
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), smul_smul,
    ENNReal.mul_inv_cancel (hp i) (measure_ne_top _ _), one_smul]

/-- Recombine the conditional laws on exactly the retained part of the state space. -/
theorem layout_sum (hm : ∀ i, MeasurableSet (I i)) (hd : Pairwise (Function.onFun Disjoint I)) :
    (∑ i, ENNReal.ofReal ((conditionalLayout G hX I hp z).m i) •
      (conditionalLayout G hX I hp z).state i) = G.restrict (⋃ i, I i) := by
  rw [Measure.restrict_iUnion hd hm, Measure.sum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ layout_restrict G hX I hp z i

#print axioms MainPaper.Scalar.conditionalLayout
#print axioms MainPaper.Scalar.conditional_mem
#print axioms MainPaper.Scalar.layout_sum

end MainPaper.Scalar
