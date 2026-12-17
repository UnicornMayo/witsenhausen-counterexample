import MRigidConsequences
import MCarryPolicy

noncomputable section
namespace MainPaper.Rigid
open MeasureTheory MainPaper.Carry
set_option maxHeartbeats 1000000

theorem sender_of_policy {G : Measure ℝ} [IsProbabilityMeasure G]
    {a : ℝ} {S : ℝ → ℝ} (P : Policy G a S) : Sender a G S :=
  sender_of_best P.pos P.mono.measurable P.signal.integrable_sq (ae_of_all _ P.best)

/-- The three assertions of Proposition 3.1, for a common control coefficient.
The two joint laws need not have the same state distribution. -/
theorem rigidity (a : ℝ) :
    (∀ (P Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      [NullSingletonClass P.fst] [NullSingletonClass Q.fst], Stationary a P → Stationary a Q →
      ∀ R : Measure (ℝ × ℝ), R ≠ 0 → R ≤ P → R ≤ Q → P = Q) ∧
    ∀ (G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G] (S : ℝ → ℝ), Sender a G S →
      (∀ T : ℝ → ℝ, Sender a G T → 0 < G {x | S x = T x} → S =ᵐ[G] T) ∧
      (∀ q : Polynomial ℝ, 0 < G {x | S x = q.eval x} →
        q.natDegree = 1 ∧ S =ᵐ[G] (fun x => q.eval x) ∧
          ∃ k b : ℝ, k ≠ 0 ∧ ∀ᵐ x ∂G, S x = k*x+b) := by
  constructor
  · intro P Q _ _ _ _ hp hq R hr h₁ h₂
    exact joint_identification hp hq hr h₁ h₂
  intro G _ _ S hs
  exact ⟨fun _ ht h => policy_identification hs ht h,affine_identification hs⟩

#print axioms sender_of_policy
#print axioms rigidity
end MainPaper.Rigid
