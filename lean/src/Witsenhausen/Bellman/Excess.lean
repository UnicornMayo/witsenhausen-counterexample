import Witsenhausen.Bellman.Stage
import Mathlib.Tactic.Linarith

/-!
# Policy excess and passing probability after rounding

This is the corollary (4.13) of the continuous Bellman comparison. The joint
state and action may live on an arbitrary space. The rounding may use a
different probability space. The adjusted cost includes the rounding margin.
-/

open MeasureTheory Set
namespace Bellman

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {G : Measure ℝ} {Q : Measure Γ}
  {X V : Ω → ℝ} {I : Set ℝ} {a J M : ℝ} {e p f g : ℝ → ℝ} {C : Γ → ℝ}

/-- The failure costs need no uniform positive separation from J. -/
theorem passing_probability_pos [IsProbabilityMeasure Q] (hC : Integrable C Q)
    (havg : (∫ γ, C γ ∂Q) ≤ J) (pass : Set Γ) (_hpass : MeasurableSet pass)
    (hfail : ∀ γ ∉ pass, J < C γ) : 0 < Q pass := by
  by_contra h
  have hnull := nonpos_iff_eq_zero.mp (not_lt.mp h)
  have hs : ∀ᵐ γ ∂Q, γ ∉ pass := by simpa [ae_iff] using hnull
  have hpos : ∀ᵐ γ ∂Q, 0 < C γ - J := hs.mono fun γ hγ => sub_pos.mpr (hfail γ hγ)
  have hnn : 0 ≤ᵐ[Q] (fun γ => C γ - J) := hpos.mono fun _ hγ => hγ.le
  have hzero : (∫ γ, C γ - J ∂Q) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    rw [integral_sub hC (integrable_const J)]
    simpa using sub_nonpos.mpr havg
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnn (hC.sub (integrable_const J))).mp hzero
  obtain ⟨γ, hγ, hγ'⟩ := (hpos.and heq).exists
  exact (ne_of_gt hγ) hγ'

/-- Between the two scalar bounds lies the exact slack of the comparison on I.
The receiver and sender integrals are genuine finite integrals even for a
randomized sender. No best-response hypothesis is imposed. -/
structure ExcessBound (μ : Measure Ω) (X V : Ω → ℝ) (G : Measure ℝ) (I : Set ℝ)
    (a : ℝ) (e p f g : ℝ → ℝ) (Q : Measure Γ) (C : Γ → ℝ) (J M : ℝ) : Prop where
  receiver_integrable : Integrable (fun y => p y * (f y - g y)^2)
  sender_integrable : Integrable (fun ω =>
    a * (X ω - V ω)^2 + e (V ω) - stage a e (X ω)) μ
  outside_integrable : IntegrableOn (stage a e) Iᶜ G
  rounding_integrable : Integrable (fun γ => C γ - M) Q
  receiver_nonneg : 0 ≤ ∫ y, p y * (f y - g y)^2
  sender_nonneg : 0 ≤ ∫ ω, a * (X ω - V ω)^2 + e (V ω) - stage a e (X ω) ∂μ
  outside_nonneg : 0 ≤ ∫ x in Iᶜ, stage a e x ∂G
  rounding_nonneg : 0 ≤ ∫ γ, C γ - M ∂Q
  identity : J - M =
    (∫ y, p y * (f y - g y)^2) +
    (∫ ω, a * (X ω - V ω)^2 + e (V ω) - stage a e (X ω) ∂μ) +
    (∫ x in Iᶜ, stage a e x ∂G) + (∫ γ, C γ - M ∂Q) +
    ((∫ x in I, stage a e x ∂G) - (∫ γ, C γ ∂Q))
  excess :
    (∫ y, p y * (f y - g y)^2) +
    (∫ ω, a * (X ω - V ω)^2 + e (V ω) - stage a e (X ω) ∂μ) +
    (∫ x in Iᶜ, stage a e x ∂G) + (∫ γ, C γ - M ∂Q) ≤ J - M
  inside_le : (∫ x in I, stage a e x ∂G) ≤ J
  expected_le : (∫ γ, C γ ∂Q) ≤ J
  passing : ∀ pass : Set Γ, MeasurableSet pass → (∀ γ ∉ pass, J < C γ) → 0 < Q pass

/-- Apply orthogonality for the fitted estimator g, then split the stage
integral over I and its complement. For a deterministic sender take
`μ = G` and `hX = MeasurePreserving.id G`. The proof only uses nonnegativity
of the observation density p. Neither normalization nor regularity of p
beyond the integrable loss is required for this implication. -/
theorem excess_cost [IsFiniteMeasure G] [IsProbabilityMeasure Q]
    (ha : 0 ≤ a) (he : ∀ s, 0 ≤ e s)
    (hm : Integrable (fun x : ℝ => x^2) G) (hX : MeasurePreserving X μ G)
    (hI : MeasurableSet I) (hp : ∀ᵐ y, 0 ≤ p y)
    (hr : Integrable (fun y => p y * (f y - g y)^2))
    (hv : Integrable (fun ω => a * (X ω - V ω)^2 + e (V ω)) μ)
    (hortho : J = (∫ y, p y * (f y - g y)^2) +
      (∫ ω, a * (X ω - V ω)^2 + e (V ω) ∂μ))
    (hC : Integrable C Q) (hlower : ∀ᵐ γ ∂Q, M ≤ C γ)
    (hround : (∫ γ, C γ ∂Q) ≤ ∫ x in I, stage a e x ∂G) :
    ExcessBound μ X V G I a e p f g Q C J M := by
  have hi := stage_integrable ha he hm
  have hix : Integrable (fun ω => stage a e (X ω)) μ :=
    hX.integrable_comp_of_integrable hi
  have hstate : (∫ ω, stage a e (X ω) ∂μ) = ∫ x, stage a e x ∂G := by
    have hmap : AEStronglyMeasurable (stage a e) (μ.map X) := by
      rw [hX.map_eq]
      exact hi.aestronglyMeasurable
    simpa only [hX.map_eq] using (integral_map hX.measurable.aemeasurable hmap).symm
  have hr0 : 0 ≤ ∫ y, p y * (f y - g y)^2 :=
    integral_nonneg_of_ae (hp.mono fun _ hy => mul_nonneg hy (sq_nonneg _))
  have hs0 : 0 ≤ ∫ ω, a * (X ω - V ω)^2 + e (V ω) - stage a e (X ω) ∂μ :=
    integral_nonneg fun ω => sub_nonneg.mpr (stage_le ha he (X ω) (V ω))
  have ht0 : 0 ≤ ∫ x in Iᶜ, stage a e x ∂G :=
    integral_nonneg (stage_nonneg ha he)
  have hc0 : 0 ≤ ∫ γ, C γ - M ∂Q :=
    integral_nonneg_of_ae (hlower.mono fun _ hγ => sub_nonneg.mpr hγ)
  have hind : (∫ x in I, stage a e x ∂G) ≤ J := by
    rw [integral_sub hv hix, hstate] at hs0
    linarith only [hs0, ht0, hr0, hortho, integral_add_compl hI hi]
  have hec := hround.trans hind
  refine ⟨hr, hv.sub hix, hi.integrableOn, hC.sub (integrable_const M), hr0, hs0, ht0, hc0,
    ?_, ?_, hind, hec, passing_probability_pos hC hec⟩
  all_goals
    rw [integral_sub hv hix, hstate, integral_sub hC (integrable_const M)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith only [hortho, integral_add_compl hI hi, hround]

end Bellman
