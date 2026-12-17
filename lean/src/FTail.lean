import ESeriesHeatSum

/-! Common hypothesis for scalar absolute values and coefficient norms. -/
noncomputable section
namespace AppendixF.Tail

def Rec (f : ℕ → ℝ) (A B : ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ ∀ j : ℕ, ((j:ℝ)+2)*f (j+2) ≤ A*f (j+1)+B*f j

end AppendixF.Tail
