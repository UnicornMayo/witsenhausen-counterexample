import DForceSource

/-! Upstream optimality, for measurable policies with finite costs.
The inner integrability condition prevents a divergent integral from
being read as zero. -/
noncomputable section
namespace AppendixD.Force
open AppendixA MeasureTheory Bayes

structure Optimal (S g : ℝ → ℝ) : Prop where
  finite : Integrable (fun x => cost g x (S x)) source
  compare : ∀ T h : ℝ → ℝ, Measurable T → Measurable h →
    (∀ᵐ x ∂source, Integrable (riskAt h (T x)) volume) →
    Integrable (fun x => cost h x (T x)) source →
    (∫ x, cost g x (S x) ∂source) ≤ ∫ x, cost h x (T x) ∂source

end AppendixD.Force
