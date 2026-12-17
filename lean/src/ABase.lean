import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
noncomputable section
namespace AppendixA
def phi (y : ℝ) := Real.exp (-(y^2)/2) / Real.sqrt (2*Real.pi)
def U (t y : ℝ) := Real.exp (t*y-t^2/2)-1
def denom (ρ : ℝ → ℝ) (b t y : ℝ) := Real.exp (t*y-t^2/2)-t*y-b*ρ y
def loss (ρ : ℝ → ℝ) (b t : ℝ) := ∫ y : ℝ, (U t y)^2 / denom ρ b t y * phi y
def mask (y : ℝ) := 1/(1+Real.exp (5-y^2))
def coeff (t : ℝ) := 1+(5.7-16*t)*t^2
def baseD (t y : ℝ) := Real.exp (t*y-t^2/2)-t*y
def M (t y : ℝ) := Real.exp (5-y^2)/t^2 + y^2/2 - (6.2-16*t)
def excess (t y : ℝ) := (U t y)^2/denom mask (coeff t) t y - (U t y)^2/baseD t y
def free (t : ℝ) := ∫ y : ℝ, (U t y)^2 / baseD t y * phi y
end AppendixA
