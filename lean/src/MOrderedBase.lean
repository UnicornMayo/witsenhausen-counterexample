import ARisk
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! Ordered targets. Indices start at zero and R uses the half-open
interval [i,j). Thus Γ i j includes endpoints i and j. -/
noncomputable section
namespace MainPaper.Ordered
open Finset
def mass (w : ℕ → ℝ) (s : Finset ℕ) := ∑ i ∈ s, w i
def mean (w g : ℕ → ℝ) (s : Finset ℕ) := (∑ i ∈ s, w i*g i) / mass w s
def loss (w g : ℕ → ℝ) (s : Finset ℕ) (h : ℝ) := ∑ i ∈ s, w i*(g i-h)^2
def best (w g : ℕ → ℝ) (s : Finset ℕ) := loss w g s (mean w g s)
def R (w g : ℕ → ℝ) (i j : ℕ) := best w g (Ico i j)
def Γ (w g : ℕ → ℝ) (i j : ℕ) :=
  (R w g i (j+1)-R w g i j)-(R w g (i+1) (j+1)-R w g (i+1) j)
def cap (u m v x y : ℝ) := u*v*(y-x)^2/(u+v+2*m)
def form (u m v x h y : ℝ) :=
  (u*m*(h-x)^2 + m*v*(y-h)^2 + u*v*(y-x)^2)/(u+m+v) -
  u*m*(h-x)^2/(u+m) - m*v*(y-h)^2/(m+v)
end MainPaper.Ordered
