import MLocalMain
import MLocalReceiver
noncomputable section
namespace MainPaper.Local
open MeasureTheory AppendixA AppendixD MainPaper.Scalar
variable {n : ℕ} {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G]
    {P : Partition n} {c : Scheme} {J₀ η₀ : ℝ} {η : Fin (n+1) → ℝ}

/-- Proposition 5.2 for an arbitrary receiver of finite cost. -/
theorem local_comparison (hs : G.map (fun x => -x) = G) {a : ℝ} {S g : ℝ → ℝ}
    (ha : 0 ≤ a) (hS : Measurable S) (hc : Integrable (fun x => (S x-x)^2) G)
    (h₂ : Integrable (fun x => (S x)^2) G)
    (hj : Overlap.joint (G.map S) id g)
    (hb : P.Bounds G c J₀ η₀ η (fittedCost a (G.restrict P.I) S)) :
    P.total G c J₀ η₀ η ≤ a * (∫ x, (S x-x)^2 ∂G) + ∫ s, risk g s ∂G.map S :=
  local_total hs hb (fittedCost_restrict_receiver ha hS hc h₂ hj P.I)
#print axioms local_comparison
end MainPaper.Local
