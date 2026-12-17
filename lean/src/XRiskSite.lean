import XRiskFull
import XRiskWeighted
import XSite
import ASubstitutionLoss

/-! Both examples of Appendix A supply concave price functions. For
continuous coefficient functions, finiteness follows from compactness
even when the weighted formula uses a separate value at zero. -/
noncomputable section
namespace WitsExt.Site
open Real Set AppendixA
set_option maxHeartbeats 1600000

theorem full_concave (a α ω t : ℝ) :
    ConcaveOn ℝ univ (fullW a α ω t) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ p q _ _ h
  simp only [fullW,smul_eq_mul]
  exact le_of_eq (by linear_combination (a*t^2 + α*(1-cos (ω*t))) * h)

theorem weighted_concave (a t : ℝ) (b J : ℝ → ℝ) :
    ConcaveOn ℝ univ (weightedW a b J t) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ p q _ _ h
  by_cases ht : t = 0
  · simp [weightedW,ht]
  simp only [weightedW,ht,↓reduceIte,smul_eq_mul]
  exact le_of_eq (by linear_combination ((1+a-J t)*t^2) * h)

variable {P : Data} {z s x H C d₀ : ℝ} {b J ρ g : ℝ → ℝ}

theorem finite_full {α ω : ℝ} (hW : P.W = fullW P.a α ω) (ξ : ℝ) :
    P.FiniteAt ξ := by
  unfold Data.FiniteAt
  rw [hW]
  apply IsCompact.bddBelow
  apply isCompact_Icc.image
  unfold fullW
  fun_prop

theorem finite_weighted (hW : P.W = weightedW P.a b J)
    (hb : ContinuousOn b (Icc 0 P.T)) (hJ : ContinuousOn J (Icc 0 P.T))
    (ξ : ℝ) : P.FiniteAt ξ := by
  let f := fun t => b t * ξ + (1 + P.a - J t)*t^2
  have hc : ContinuousOn f (Icc 0 P.T) := by unfold f; fun_prop
  obtain ⟨l,hl⟩ := (isCompact_Icc.image_of_continuousOn hc).bddBelow
  refine ⟨min ξ l,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  change min ξ l ≤ P.W t ξ
  rw [hW,weightedW]
  split
  · exact min_le_left _ _
  exact (min_le_right _ _).trans (hl (mem_image_of_mem f ht))

theorem full_local {e d dd : ℝ → ℝ} {α ω : ℝ}
    (hW : P.W = fullW P.a α ω) (hτ : P.τ z = 0)
    (he : ∀ y, HasDerivAt e (d y) y) (hd : ∀ y, HasDerivAt d (dd y) y)
    (hz : d z = 0) (hw : 0 < ω) (hc : ∀ y, 0 ≤ dd y + ω^2*(e y-α))
    (hT : P.T ≤ π/ω) (hm : H = P.a*(x-s)^2 + e s) (hs : |s-z| ≤ d₀)
    (ht : H < C → |s-z| ≤ d₀ → |s-z| ≤ P.T) :
    min C (P.price z (e z) x) ≤ H := by
  refine Data.local_cost (finite_full hW (e z)) (slope:=d z) (by rw [hz,hτ,mul_zero])
    hm hs fun hh hu => ⟨ht hh hu,?_⟩
  rw [hW]
  exact full_price he hd hz hw hc hT (ht hh hu) P.a

theorem weighted_local (hW : P.W = weightedW P.a b J)
    (hb : P.FiniteAt (weightedRisk ρ g z)) (hg : Estimator g) (hρ : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Icc (0:ℝ) 1) (hsym : Function.Even ρ)
    (hl : LossBound ρ b J P.T) (hz : deriv (risk g) z = -2*P.a*P.τ z)
    (hm : H = P.a*(x-s)^2 + risk g s) (hs : |s-z| ≤ d₀)
    (ht : H < C → |s-z| ≤ d₀ → |s-z| ≤ P.T) :
    min C (P.price z (weightedRisk ρ g z) x) ≤ H := by
  refine Data.local_cost hb hz hm hs fun hh hu => ⟨ht hh hu,?_⟩
  rw [hW]
  exact weighted_price hg hρ hr hsym hl (ht hh hu) z P.a

/-- The verified parameter-specific weighted loss supplies the general
positive-magnitude premise, with no new numerical checks. -/
theorem type_one_loss : LossBound mask coeff (fun t => 0.52*t) 0.46 :=
  fun _ ht hu => ⟨Filter.Eventually.of_forall (positive_denom ht hu),
    Substitution.combined_loss ht hu⟩

#print axioms full_concave
#print axioms weighted_concave
#print axioms full_local
#print axioms weighted_local
#print axioms finite_weighted
#print axioms type_one_loss
end WitsExt.Site
