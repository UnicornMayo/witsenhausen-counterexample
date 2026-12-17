import MCarryStieltjes
import MOrderedGaussianOrder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry AppendixA AppendixF

def Test (O : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ tsupport f ⊆ O

def rankMeasure (a : ℝ) (Q T : ℝ → ℝ) :=
  (dT T).withDensity (fun u => ENNReal.ofReal (a * deriv Q u))
def obs (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal ((Mix.p μ y)⁻¹))
abbrev Hilb (μ : Measure ℝ) := Lp ℝ 2 (obs μ)

def K (μ : Measure ℝ) (s y : ℝ) := (s - Mix.g μ y) * phi (y-s)
def K' (μ : Measure ℝ) (s y : ℝ) := (1 + (s - Mix.g μ y)*(y-s)) * phi (y-s)
end MainPaper.Strict
