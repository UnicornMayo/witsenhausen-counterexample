import XAverage
import XVariation

/-! E.5. The same weights must be used for the value, linear term and curvature. -/
noncomputable section
open Matrix
namespace WitsExt.Variation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {s : Set H} {a h x g p q : H} {J Φ : H → ℝ}
  {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m]

/-- Theorem E.5 in the manuscript. Only the quadratic values of M are used, so
symmetry of M is unnecessary. The first conclusion retains the exact remainder. -/
theorem continuous_switch
    (hc : ConvexOn ℝ s (J - Φ)) (hΦ : ConvexOn ℝ s Φ)
    (ha : a ∈ s) (hh : h ∈ s) (hx : x ∈ s)
    (hg : HasGradientWithinAt J g s a) (hp : HasGradientWithinAt Φ p s a)
    (hq : HasGradientWithinAt Φ q s h) (hm : IsMinOn (model Φ a g p) s h)
    {D : ℝ} (hD : 0 < D) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (M : ι → Matrix n n ℝ) (B : ι → Matrix m n ℝ) (Q : ι → Matrix m m ℝ)
    (hQ : ∀ i, (Q i).PosDef) (v : n → ℝ)
    (hval : v ⬝ᵥ (avg w M) *ᵥ v ≤ J a / D)
    (hloss : -model Φ a g p h / D ≤ penalty (avg w Q) (avg w B) v) :
    0 ≤ divergence Φ x h q ∧
    J a + model Φ a g p h + divergence Φ x h q ≤ J x ∧
    D * (∑ i, w i * (v ⬝ᵥ (M i - (B i)ᵀ * (Q i)⁻¹ * B i) *ᵥ v)) +
      divergence Φ x h q ≤ J x := by
  have hj := remainder hc ha hh hx hg hp hq hm
  refine ⟨nonneg hΦ hq hh hx, hj, ?_⟩
  have h1 := (le_div_iff₀' hD).mp hval
  have h2 := (div_le_iff₀' hD).mp (hloss.trans (average_penalty w hw hw' Q hQ B v))
  simp only [avg, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h1
  simp only [sub_mulVec, dotProduct_sub, mul_sub, Finset.sum_sub_distrib]
  unfold penalty at h2
  linarith only [hj,h1,h2]

#print axioms continuous_switch
end WitsExt.Variation
