import WitsenhausenComplete
open MeasureTheory AppendixA

#check AppendixA.gaussian_translation
#check AppendixA.positive_denom
#check AppendixA.Substitution.combined_loss
#print axioms AppendixA.gaussian_translation
#print axioms AppendixA.Substitution.combined_loss

/-- Reconstruct all three clauses directly from the stronger joint estimate
and the existing pointwise positivity proof. The old proof stays available. -/
theorem retained_translation {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) :
    (∀ y, 0 < denom mask (coeff t) t y) ∧ Integrable (charge (coeff t) t) volume ∧
    loss mask (coeff t) t ≤ 0.001 + 0.52*t := by
  obtain ⟨hi,hl⟩ := AppendixA.Substitution.combined_loss ht hu
  exact ⟨positive_denom ht hu, hi, by linarith only [hl]⟩

#print axioms retained_translation
#check AppendixE.Lane.Trial.reference
#check AppendixE.Lane.Chart.bivariate
#check AppendixE.Lane.Chart.physical
#check AppendixE.Lane.Chart.oriented
#check AppendixE.Lane.Geometry.all_faces
#print axioms AppendixE.Lane.Trial.reference
#print axioms AppendixE.Lane.Chart.physical
#print axioms AppendixE.Lane.Geometry.all_faces
