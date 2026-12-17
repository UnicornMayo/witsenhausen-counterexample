import DSlope
import DSlopeFitted
import DSlopeGaussian

/-! D.3 with the actual Gaussian estimators. The only branch-local inputs
are the short branch conditions and two action gaps, in either order. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA

variable {S g σ σ' : ℝ → ℝ} {L U y k l : ℝ}

theorem fitted_group (h : L < U) (hs : Measurable S) :
    Fitted (group L U) S (fit (group L U) S) := by
  let _ := group_prob h
  exact fitted _ hs

theorem fitted_source (hs : Measurable S) :
    Fitted source S (fit source S) :=
  fitted _ hs

theorem branch_max (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hd : Separated S L U (σ L) (σ U) k l) :
    ∃ x ∈ Icc L U, (∀ z ∈ Icc L U, σ' z ≤ σ' x) ∧ σ' x < 0.041+0.033*risk g y :=
  slope_max h hf (fitted_group h.interval hf.measurable) hd

theorem branch_slope (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hd : Separated S L U (σ L) (σ U) k l) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 0.041+0.033*risk g y ∧
      ∀ x ∈ Icc L U, |σ x-y| ≤ p*|x-y| ∧ σ' x ≤ p :=
  slope_bound h hf (fitted_group h.interval hf.measurable) hd

theorem branch_variance (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hd : Separated S L U (σ L) (σ U) k l) :
    actionVar S L U ≤ (0.041+0.033*risk g y)^2*stateVar L U :=
  action_bound h hf (fitted_group h.interval hf.measurable) hd

theorem slope_separated (hs : Measurable S) (h : Short S (fit source S) σ σ' L U y)
    (hd : Separated S L U (σ L) (σ U) k l) :
    sSup (σ' '' Icc L U) < 0.041+0.033*risk (fit source S) y :=
  slope_sup h (fitted_source hs) (fitted_group h.interval hs) hd

theorem slow_restricted {a b s : ℝ} (hl : L < U) (hs : Measurable S)
    (h : Band (group L U) S a b) (hc : s ∈ Icc a b) (hw : b-a ≤ 1.17)
    (hd : Separated S L U a b k l) :
    2-4*n (group L U) S (fit (group L U) S) s-0.032 ≤
    curve (fit source S) s+1.25*risk (fit source S) s :=
  restricted (group_positive hl) (fitted_source hs) (fitted_group hl hs) h hc hw hd

#print axioms slope_separated
#print axioms branch_slope
#print axioms slow_restricted
#print axioms AppendixD.Trunc.tilted_tail
end AppendixD.Bayes
