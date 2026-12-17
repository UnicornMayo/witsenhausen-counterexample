import MBudgetBinary
import MOrderedGroups
noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixF AppendixA MainPaper.Ordered MainPaper.Budget
def weights (μ : Measure ℝ) (t : ℝ) : Bool → ℝ → ℝ
  | false => Mix.p μ
  | true => fun y => phi (y-t)
def targets (μ : Measure ℝ) (t : ℝ) : Bool → ℝ → ℝ
  | false => Mix.g μ
  | true => fun _ => t
def costB (μ : Measure ℝ) (t k : ℝ) :=
  penalty μ (ENNReal.ofReal k • Measure.dirac t)
def prices (μ : Measure ℝ) (t r : ℝ) :=
  {v : ℝ | ∃ k : ℝ, 0 < k ∧ v = (costB μ t k - r) / k}
def bEnd (μ : Measure ℝ) (t r : ℝ) := sSup (prices μ t r)
def Above (μ : Measure ℝ) (t : ℝ) : Prop := ∀ x ∈ μ.support, x ≤ t
structure Terminal (μ ν : Measure ℝ) : Prop where
  le : ν ≤ μ
  pos : ν ≠ 0
  order : ∀ x ∈ (μ - ν).support, ∀ y ∈ ν.support, x ≤ y
def plus (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) := Mix.p μ y * max (g y - Mix.g μ y) 0 ^ 2
def minus (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) := Mix.p μ y * max (Mix.g μ y - g y) 0 ^ 2
def Rplus (μ : Measure ℝ) (g : ℝ → ℝ) := ∫ y, plus μ g y
def Rminus (μ : Measure ℝ) (g : ℝ → ℝ) := ∫ y, minus μ g y
end MainPaper.Continue
