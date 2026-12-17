import Witsenhausen.Bellman.Main
import Witsenhausen.Bellman.Excess

/-!
# From an admissible list to policy excess

This joins (4.11) to (4.13) when the adjusted rounding cost is dominated
in expectation by the comparison on the selected list. The more general
version in Excess only assumes domination by the restricted stage integral.
-/
open MeasureTheory Set
namespace Bellman.Sites

/-- The cost decomposition supplied by orthogonality is the policy input.
Rounding can use an unrelated probability space. No best response is assumed. -/
theorem Admitted.rounded_excess {Ω Γ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {G : Measure ℝ} [IsFiniteMeasure G] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {X S : Ω → ℝ} {I : Set ℝ} {D : Sites V (G.restrict I)} {l : List V}
    {g p f : ℝ → ℝ} {C : Γ → ℝ} {J M : ℝ}
    (sel : D.Admitted g l) (hg : D.Estimates g)
    (hm : Integrable (fun x : ℝ => x^2) G) (hX : MeasurePreserving X μ G)
    (hI : MeasurableSet I) (hp : ∀ᵐ y, 0 ≤ p y)
    (hr : Integrable (fun y => p y * (f y - g y)^2))
    (hv : Integrable (fun ω => D.r.a * (X ω - S ω)^2 + D.e g (S ω)) μ)
    (hortho : J = (∫ y, p y * (f y - g y)^2) +
      (∫ ω, D.r.a * (X ω - S ω)^2 + D.e g (S ω) ∂μ))
    (hC : Integrable C Q) (hlower : ∀ᵐ γ ∂Q, M ≤ C γ)
    (hround : (∫ γ, C γ ∂Q) ≤ D.comparisonCost l) :
    ExcessBound μ X S G I D.r.a (D.e g) p f g Q C J M :=
  excess_cost D.r.a_pos.le hg.nonneg hm hX hI hp hr hv hortho hC hlower
    (hround.trans (sel.comparison hg (hg.integrable hm.restrict)))

end Bellman.Sites
