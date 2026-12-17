import ARisk
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
noncomputable section
namespace MainPaper.Budget
open MeasureTheory
variable {ι : Type} [Fintype ι]
def total (l : ι → ℝ → ℝ) (y : ℝ) := ∑ i, l i y
def ν (l : ι → ℝ → ℝ) : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (total l y))
def err (l h : ι → ℝ → ℝ) (i : ι) (g : ℝ → ℝ) (y : ℝ) := l i y * (g y - h i y)^2
def risk (l h : ι → ℝ → ℝ) (i : ι) (g : ℝ → ℝ) := ∫ y, err l h i g y
structure Data (l h : ι → ℝ → ℝ) : Prop where
  pos : ∀ i y, 0 ≤ l i y
  int : ∀ i, Integrable (l i)
  sq : ∀ i, MemLp (h i) 2 (ν l)
def mean (l h : ι → ℝ → ℝ) (w : ι → ℝ) (y : ℝ) :=
  (∑ i, w i * l i y * h i y) / (∑ i, w i * l i y)
def charge (l h : ι → ℝ → ℝ) (w : ι → ℝ) (y : ℝ) :=
  ∑ i, w i * err l h i (mean l h w) y
def price (l h : ι → ℝ → ℝ) (w : ι → ℝ) := ∫ y, charge l h w y
end MainPaper.Budget
