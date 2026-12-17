import AElement
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Gaussian convolution in the weight-change lemma. -/
noncomputable section
namespace AppendixB.Weight
open Real MeasureTheory

def integrand (ψ : ℝ → ℝ) (d L u : ℝ) := exp (-u^2/(2*d^2)) * ψ (u-L)
def Z (ψ : ℝ → ℝ) (d L : ℝ) := ∫ u, integrand ψ d L u

end AppendixB.Weight
