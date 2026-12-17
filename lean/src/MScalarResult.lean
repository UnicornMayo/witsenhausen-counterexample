import MScalarMain
import MScalarCondition

/-! Conditional intervals and pointwise forms of Theorem 5.1. -/
noncomputable section
namespace MainPaper.Scalar
open MeasureTheory
set_option maxHeartbeats 1800000

theorem partition_policy {n : ℕ} (G : Measure ℝ) [IsFiniteMeasure G] [NullSingletonClass G]
    (hX : MemLp id 2 G) (I : Fin n → Set ℝ) (hp : ∀ i, G (I i) ≠ 0)
    (hm : ∀ i, MeasurableSet (I i)) (hd : Pairwise (Function.onFun Disjoint I))
    {S : ℝ → ℝ} (hS : Measurable S) (h₂ : MemLp S 2 G) (a : ℝ) :
    let z := fun i => ∫ x, S x ∂ProbabilityTheory.cond G (I i)
    let θ := conditionalLayout G hX I hp z
    ∃ V : Shape n, (∀ i, S =ᵐ[θ.state i] action θ V i) ∧
      fitted θ V a = fittedCost a (G.restrict (⋃ i, I i)) S := by
  intro z θ
  obtain ⟨V,hV⟩ := realize θ hS (conditional_mem G hX I hp z h₂) (fun _ => rfl)
  refine ⟨V,hV,?_⟩
  rw [fitted_eq θ V a hV,layout_sum G hX I hp z hm hd]

/-- A pointwise witness also gives the ordinary real infimum
whenever that infimum is finite. -/
theorem scalar_witness {Pol : Type*} {J : Pol → ℝ} {Jstar : ℝ}
    (hmin : IsLeast (Set.range J) Jstar) {Θ : Set ℝ} {p : ℝ → Params}
    (hp : ∀ b ∈ Θ, (p b).Valid) (a : ℝ)
    (h : ∀ x, J x = Jstar → ∃ b ∈ Θ, ∃ (k : ℕ) (θ₀ θ₁ : Layout k) (V₀ V₁ : Shape k),
      Estimates (p b) a (J x) θ₀ θ₁ V₀ V₁) :
    (∃ b ∈ Θ, (p b).bound ≤ Jstar) ∧
    (BddBelow ((fun b => (p b).bound) '' Θ) → sInf ((fun b => (p b).bound) '' Θ) ≤ Jstar) := by
  obtain ⟨x,hx⟩ := hmin.1
  obtain ⟨b,hb,_,_,_,_,_,he⟩ := h x hx
  have hle := (bound_of_estimates (hp b hb) he).trans hx.le
  exact ⟨⟨b,hb,hle⟩,fun hbb => (csInf_le hbb ⟨b,hb,rfl⟩).trans hle⟩

#print axioms scalar_witness
#print axioms partition_policy
end MainPaper.Scalar
