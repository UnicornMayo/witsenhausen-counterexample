import BLinear
import BBounds
import BMinimum
import BUnmask

/-! The projected risk hypotheses in the continuous Bellman comparison. -/
noncomputable section
namespace AppendixB
open AppendixA
variable {A : Bool} {g : ℝ → ℝ} {s z ξ : ℝ}

theorem project_linear (hg : Estimator g)
    (he : risk g z ≤ if A then 0.12 else 0.34)
    (hξ : ξ = if A then mark g z else risk g z)
    (h : 2 ≤ |s-z|) (hs : risk (project s z g) s < 0.48) :
    intercept A ξ - 0.36*|s-z| < risk (project s z g) s :=
  project_linear_of one_wall weighted_wall hg he hξ h hs

theorem project_clipped (hg : Estimator g)
    (he : risk g z ≤ if A then 0.12 else 0.34)
    (hξ : ξ = if A then mark g z else risk g z)
    (h : 2 ≤ |s-z|) :
    min 0.48 (intercept A ξ - 0.36*|s-z|) ≤ risk (project s z g) s :=
  project_clipped_of one_wall weighted_wall hg he hξ h

theorem project_wall (hg : Estimator g)
    (he : risk g z ≤ if A then 0.12 else 0.34)
    (hξ : ξ = if A then mark g z else risk g z)
    (h : 2 ≤ |s-z|) (hs : risk g s < 0.48) :
    0.34 + 0.36*(reach A ξ - |s-z|) ≤ risk (project s z g) s :=
  project_wall_of one_wall weighted_wall hg he hξ h hs

#print axioms project_clipped
#print axioms project_wall
end AppendixB
