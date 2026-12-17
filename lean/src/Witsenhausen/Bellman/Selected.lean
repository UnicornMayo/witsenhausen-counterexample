import Witsenhausen.Bellman.Main

/-!
# Selected paths under a joint state and action law

The integrable policy cost dominates the nonnegative stage value. Thus
even integrability of the *unrestricted* stage value follows from the
policy hypotheses. This works without a second moment of the state law,
and without assuming that the sender attains the pointwise infimum.
-/

open MeasureTheory Set
noncomputable section
namespace Bellman

/-- The restriction of the stage integral to a test region is no larger
than the total cost of any competitor with the same state marginal. -/
theorem stage_of_policy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Measure ℝ} {X S : Ω → ℝ} {a : ℝ} {e : ℝ → ℝ}
    (ha : 0 ≤ a) (he : ∀ s, 0 ≤ e s) (hX : MeasurePreserving X μ G)
    (hc : Integrable (fun ω => a * (X ω - S ω)^2 + e (S ω)) μ) :
    Integrable (stage a e) G ∧
    ∀ I : Set ℝ, (∫ x in I, stage a e x ∂G) ≤ ∫ ω, a * (X ω - S ω)^2 + e (S ω) ∂μ := by
  have hm := (stage_usc ha he).measurable
  have hi : Integrable (stage a e ∘ X) μ := by
    apply hc.mono' (hm.comp hX.measurable).aestronglyMeasurable
    filter_upwards with ω
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (stage_nonneg ha he _)]
    exact stage_le ha he _ _
  have hs : Integrable (stage a e) G := by
    rw [← hX.map_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable hX.measurable.aemeasurable).2 hi
  refine ⟨hs, fun I => (setIntegral_le_integral hs (ae_of_all _ (stage_nonneg ha he))).trans ?_⟩
  rw [← hX.map_eq, integral_map hX.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono hi hc fun ω => stage_le ha he (X ω) (S ω)

namespace Sites
variable {V : Type*} {G : Measure ℝ} {I : Set ℝ} {D : Sites V (G.restrict I)}
    {g : ℝ → ℝ} {π : Measure (ℝ × ℝ)} {l : List V} {x u v : V} {xs : List V}

/-- The integrand after averaging over the observation at an action. -/
def policyCost (D : Sites V (G.restrict I)) (g : ℝ → ℝ) (p : ℝ × ℝ) :=
  D.r.a * (p.1 - p.2)^2 + D.e g p.2

theorem Estimates.policy (hg : D.Estimates g) (hG : π.map Prod.fst = G)
    (hc : Integrable (D.policyCost g) π) :
    Integrable (D.H g) G ∧ (∫ x in I, D.H g x ∂G) ≤ ∫ p, D.policyCost g p ∂π := by
  have h := stage_of_policy (X := Prod.fst) (S := Prod.snd) D.r.a_pos.le hg.nonneg
    (μ := π) (G := G) ⟨measurable_fst, hG⟩ hc
  exact ⟨h.1, h.2 I⟩

variable [IsFiniteMeasure π]

/-- Equation (4.11) and its policy consequence, including the empty path. -/
theorem Admitted.policy_comparison (sel : D.Admitted g l) (hg : D.Estimates g)
    (hG : π.map Prod.fst = G) (hc : Integrable (D.policyCost g) π) :
    D.comparisonCost l ≤ (∫ x in I, D.H g x ∂G) ∧
    (∫ x in I, D.H g x ∂G) ≤ (∫ p, D.policyCost g p ∂π) ∧
    D.comparisonCost l ≤ (∫ p, D.policyCost g p ∂π) := by
  have : IsFiniteMeasure G := by rw [← hG]; infer_instance
  obtain ⟨hi, hle⟩ := hg.policy hG hc
  have hit := sel.comparison hg hi.integrableOn
  exact ⟨hit, hle, hit.trans hle⟩

/-- A backward subsolution and the empty-list bound give a policy lower
bound directly. This implication does not need bounded graph costs. -/
theorem Admitted.certified_policy_lower (sel : D.Admitted g l) (hg : D.Estimates g)
    (hG : π.map Prod.fst = G) (hc : Integrable (D.policyCost g) π)
    {M : ℝ} {b : V → ℝ} (h0 : M ≤ D.r.c * (G.restrict I).real univ)
    (hb : D.graph.BackSub b) (hstart : ∀ u, M ≤ D.left u + b u) :
    M ≤ ∫ p, D.policyCost g p ∂π := by
  have : IsFiniteMeasure G := by rw [← hG]; infer_instance
  obtain ⟨hi, hle⟩ := hg.policy hG hc
  exact (certified_lower sel hg hi.integrableOn h0 hb hstart).trans hle

/-- Every observed first site, last site and adjacent pair passes its
Bellman test at any threshold above the actual policy cost. -/
theorem Selected.policy_tests (sel : D.Selected g x xs) (hg : D.Estimates g)
    (hG : π.map Prod.fst = G) (hc : Integrable (D.policyCost g) π)
    (hb : D.graph.Bounds) {U : ℝ} (hU : (∫ p, D.policyCost g p ∂π) ≤ U) :
    D.graph.left x + D.graph.back x ≤ U ∧
    D.graph.fwd (endSite x xs) + D.graph.right (endSite x xs) ≤ U ∧
    ∀ u v, List.IsInfix [u,v] (x :: xs) →
      D.graph.fwd u + D.graph.edge u v + D.graph.back v ≤ U := by
  have : IsFiniteMeasure G := by rw [← hG]; infer_instance
  obtain ⟨hi, hle⟩ := hg.policy hG hc
  exact sel.tests hg hi.integrableOn hb (hle.trans hU)

/-- The exclusion statement of Theorem 4.8 in terms of the constrained
infimum. The joint policy may randomize its action given the state. -/
theorem Selected.exclude_policy_edge (sel : D.Selected g x xs) (hg : D.Estimates g)
    (hG : π.map Prod.fst = G) (hc : Integrable (D.policyCost g) π)
    (hb : D.graph.Bounds) {U : ℝ} (hU : (∫ p, D.policyCost g p ∂π) ≤ U)
    (huv : D.link u v) (ht : U < sInf (D.graph.edgeCosts u v)) :
    ¬ List.IsInfix [u,v] (x :: xs) := by
  rw [D.graph.edge_inf hb huv] at ht
  exact fun h => not_le.mpr ht ((sel.policy_tests hg hG hc hb hU).2.2 u v h)

end Sites

/-- Gaussian comparison and Bellman optimality for an integrable joint policy. -/
theorem gaussian_policy_comparison {V : Type*} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] {G : Measure ℝ} {I : Set ℝ} {D : Sites V (G.restrict I)}
    {g : ℝ → ℝ} {l : List V} (hG : π.map Prod.fst = G)
    (hnoise : D.law = normalAt) (hg : LinearEstimator g)
    (hc : Integrable (D.policyCost g) π) (sel : D.Admitted g l) (hb : D.graph.Bounds) :
    D.comparisonCost l ≤ (∫ t in I, D.H g t ∂G) ∧
    (∫ t in I, D.H g t ∂G) ≤ (∫ p, D.policyCost g p ∂π) ∧
    D.comparisonCost l ≤ (∫ p, D.policyCost g p ∂π) ∧ D.graph.Optimality := by
  obtain ⟨h₁,h₂,h₃⟩ := sel.policy_comparison (D.gaussian_estimates hg hnoise) hG hc
  exact ⟨h₁, h₂, h₃, Graph.optimality hb⟩

end Bellman
#print axioms Bellman.stage_of_policy
#print axioms Bellman.Sites.Admitted.policy_comparison
#print axioms Bellman.Sites.Selected.policy_tests
#print axioms Bellman.Sites.Selected.exclude_policy_edge
#print axioms Bellman.Sites.Estimates.policy
#print axioms Bellman.Sites.Admitted.certified_policy_lower
#print axioms Bellman.gaussian_policy_comparison
