import ARisk

/-! Observation weights stay fixed while the action varies. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA

def weighted (ρ g : ℝ → ℝ) (s : ℝ) :=
  ∫ y : ℝ, (g y-s)^2 * ρ y * phi (y-s)

structure Test where
  ρ : ℝ → ℝ
  meas : Measurable ρ
  lo : ∀ y, 0 ≤ ρ y
  hi : ∀ y, ρ y ≤ 1
  t : ℝ
  j : ℕ

def Test.value (T : Test) (g : ℝ → ℝ) := iteratedDeriv T.j (weighted T.ρ g) T.t
end MainPaper.Gaussian
