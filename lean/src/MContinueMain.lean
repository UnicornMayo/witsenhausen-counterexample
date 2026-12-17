import MContinueInf
import MContinueAbove
import MContinueSplit

noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD MainPaper.Scalar Set
set_option maxHeartbeats 1800000

variable {μ ν G H : Measure ℝ} {S g : ℝ → ℝ} {P : ℝ → ℝ → EReal} {a : ℝ}

theorem common_nonneg (ha : 0 ≤ a) (G : Measure ℝ) (S g : ℝ → ℝ) :
    0 ≤ common a G S g :=
  add_nonneg (mul_nonneg ha (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg (risk_nonneg g))

theorem action_sq (hS : Measurable S) (h₂ : Integrable (fun x => (S x)^2) G) :
    Integrable (fun x => x^2) (G.map S) :=
  (integrable_map_measure (by fun_prop) hS.aemeasurable).mpr h₂

theorem retained_common [IsFiniteMeasure G] (a : ℝ)
    (hS : Measurable S) (h₂ : Integrable (fun x => (S x)^2) G)
    (hp : G.map S ≠ 0) (hg : Measurable g) (hj : Overlap.joint (G.map S) id g) :
    common a G S g = fittedCost a G S + Rplus (G.map S) g + Rminus (G.map S) g := by
  rw [common,fittedCost,(retained hp (action_sq hS h₂) hg hj).2.2]
  ring

/-- The right region and the retained action measure may come from
different finite laws. The order assumption uses only the terminal support. -/
theorem continuation_laws [IsFiniteMeasure μ] [IsFiniteMeasure H]
    (ha : 0 ≤ a) (h : Terminal μ ν) (h₂ : Integrable (fun x => x^2) μ)
    (hS : Measurable S) (hg : Measurable g) (hj : Overlap.joint μ id g)
    (hc : Integrable (fun x => (S x-x)^2) H) (ht : Overlap.joint (H.map S) id g)
    (ho : ∀ s ∈ ν.support, ∀ t ∈ (H.map S).support, s ≤ t)
    (hl : ∀ᵐ x ∂H, P x (S x) ≤ (e g (S x) : EReal)) :
    stopping a μ ν H P ≤ ENNReal.ofReal (common a H S g + Rplus μ g) := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h.le
  have hi := (retained h.full_pos h₂ hg hj).1
  have hu := stop_bound a h h₂ hg hi (h.tail_above hS ho) hl
  rw [tailCost_eq ha hS hc ht] at hu
  rw [ENNReal.ofReal_add (common_nonneg ha _ _ _) (show 0 ≤ Rplus μ g from integral_nonneg (plus_pos _ _))]
  exact hu

/-- Theorem 5.3 with the original, unnormalized measures on I and I₊.
No interval shape is needed for the retained set once its action order holds. -/
theorem continuation [IsFiniteMeasure G] (ha : 0 ≤ a)
    (hS : Measurable S) (hg : Measurable g)
    (h₂ : Integrable (fun x => (S x)^2) G)
    (hc : Integrable (fun x => (S x-x)^2) G) (hj : Overlap.joint (G.map S) id g)
    {I : Set ℝ} {x₀ : ℝ} (h : Terminal ((G.restrict I).map S) ν)
    (ho : ∀ s ∈ ν.support, ∀ t ∈ ((G.restrict (Ioi x₀)).map S).support, s ≤ t)
    (hl : ∀ᵐ x ∂G.restrict (Ioi x₀), P x (S x) ≤ (e g (S x) : EReal)) :
    stopping a ((G.restrict I).map S) ν (G.restrict (Ioi x₀)) P ≤
      ENNReal.ofReal (common a (G.restrict (Ioi x₀)) S g + Rplus ((G.restrict I).map S) g) :=
  continuation_laws ha h (action_sq hS h₂.restrict) hS hg (joint_of_restrict hS hj I)
    hc.restrict (joint_of_restrict hS hj (Ioi x₀)) ho hl

#print axioms retained_common
#print axioms continuation_laws
#print axioms continuation
end MainPaper.Continue
