import BJoint
import BClip
import BMoments

/-! Passing any uniform lower bound on the restricted Bellman integral to
the original control problem, including randomized sender policies. -/
noncomputable section
namespace AppendixB
open AppendixA MeasureTheory ProbabilityTheory
variable {g : ℝ → ℝ} {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {L : ℝ}

theorem joint_transfer (hl : ∀ f, Estimator f → L ≤ restrictedValue f)
    (hx : P.map Prod.fst = gaussianReal 0 25) (hg : Measurable g)
    (hc : Integrable (raw g) (P.prod (gaussianReal 0 1))) :
    L ≤ ∫ p, raw g p ∂P.prod (gaussianReal 0 1) := by
  have hs := action_moment hx hc (fun p => le_add_of_nonneg_right (sq_nonneg _))
  apply remove_growth hg hc hs
  exact fun f hf hi => (hl f hf).trans (independent_bound hf hx (fun _ => rfl) hi)

theorem extended_transfer (hl : ∀ f, Estimator f → L ≤ restrictedValue f)
    (hx : P.map Prod.fst = gaussianReal 0 25) (hg : Measurable g) :
    ENNReal.ofReal L ≤ ∫⁻ p, ENNReal.ofReal (raw g p) ∂P.prod (gaussianReal 0 1) := by
  have hp : 0 ≤ᵐ[P.prod (gaussianReal 0 1)] raw g :=
    Filter.Eventually.of_forall fun p => show 0 ≤ raw g p by unfold raw; positivity
  by_cases hc : Integrable (raw g) (P.prod (gaussianReal 0 1))
  · rw [← ofReal_integral_eq_lintegral_ofReal hc hp]
    exact ENNReal.ofReal_le_ofReal (joint_transfer hl hx hg hc)
  have hm : Measurable (raw g) := by unfold raw; fun_prop
  apply le_of_not_gt
  intro h
  exact hc ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr (h.trans_le le_top)⟩
#print axioms joint_transfer
#print axioms extended_transfer
end AppendixB
