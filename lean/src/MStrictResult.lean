import MStrictJump
import MStrictFinite
import MCarryResult

noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry MainPaper.Scalar Set
set_option maxHeartbeats 1800000

def Optimal (a : ℝ) (G : Measure ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ V : ℝ → ℝ, Measurable V → MemLp V 2 G → fittedCost a G S ≤ fittedCost a G V

variable {G : Measure ℝ} [IsProbabilityMeasure G] {a : ℝ} {S γ : ℝ → ℝ}

theorem regular (q : Quantile G) (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x)))
    (P : Policy G a S) (ho : Optimal a G S) :
    Regular q.Q (S ∘ q.Q) a := by
  obtain ⟨h₁,h₂⟩ := quantile_regular q hc hp he
  refine ⟨P.ranked q,h₁,h₂,fun D => ?_⟩
  apply sub_nonneg.mp
  rw [← carry P q D]
  exact sub_nonneg.mpr (ho _ (q.move_meas D P.mono.measurable)
    (q.move_sq D P.mono.measurable P.signal))

/-- Theorem 3.3. The same extension works on every compact rank set.
The cost comparison uses the receiver fitted to the moved policy. -/
theorem strict (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x)))
    (P : Policy G a S) (ho : Optimal a G S) :
    let q := quantile_density G hc hp he
    let T := S ∘ q.Q
    ∃ A : Transform a q.Q T, Realizes A ∧ (∀ v, ‖A v‖ ≤ ‖v‖) ∧
    ∀ I : Set ℝ, IsCompact I → I ⊆ U →
      (∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ v : Space a q.Q T, (∀ᵐ u ∂rankMeasure a q.Q T, u ∉ I → v u = 0) →
          ‖A v‖^2 ≤ ρ * ‖v‖^2) ∧
      (∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧
        ∀ (f : ℝ → ℝ) (hf : Test U f), tsupport f ⊆ I →
        (∀ u ∈ U, |deriv f u| ≤ δ) →
          ∃ hp' : ∀ u, 0 < 1 + deriv f u,
            let S' := q.move (hf.shift hp') S
            c * energy a q.Q T f ≤ fittedCost a G S' - fittedCost a G S) := by
  intro q T
  have b := regular q hc hp he P ho
  obtain ⟨A,hn,hA⟩ := b.extension
  refine ⟨A,hA,hn,fun I hI hi => ?_⟩
  obtain ⟨ρ,hρ,hρ',hs⟩ := b.local_bound hA (policy_strict P q) hn hI hi
  obtain ⟨δ,c,hd,hδ,hh,h⟩ := b.finite_change hA hI hi hρ hρ' hs
  refine ⟨⟨ρ,hρ,hρ',hs⟩,δ,c,hd,hδ,hh,fun f hf hfi hb => ⟨hf.pos hδ hb,?_⟩⟩
  intro S'
  unfold S'
  rw [carry P q]
  exact h f hf hfi hb (hf.pos hδ hb)

#print axioms regular
#print axioms strict
end MainPaper.Strict
