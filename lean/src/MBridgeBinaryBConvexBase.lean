import ABase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Gaussian binary comparison in the midpoint variables. Here ξ is the squared
separation and L the logarithm of the first relative weight. The two signed
arguments of the domain conditions are −L and L respectively.
-/
noncomputable section
namespace AppendixB.Binary
open Real

structure Params where
  c₁ : ℝ
  c₂ : ℝ
  α₁ : ℝ
  α₂ : ℝ
  hc₁ : 0 ≤ c₁
  hc₂ : 0 ≤ c₂
  hα₁ : 0 < α₁
  hα₂ : 0 < α₂

def side (c α ξ s : ℝ) : Prop :=
  (2*α-1) * (c * exp (-(2*α-1)*ξ/(4*α))) * exp s ≤ 1

def Domain (p : Params) (ξ L : ℝ) : Prop :=
  0 < ξ ∧ side p.c₁ p.α₁ ξ (-L) ∧ side p.c₂ p.α₂ ξ L

/-- Denominator before substituting the perspective u = z²/(2ξ). -/
def raw (p : Params) (ξ L z u : ℝ) :=
  exp (u+z/2-L) * (1 + p.c₁ * exp (-p.α₁ * (2*u+z+ξ/4))) +
  exp (u-z/2)   * (1 + p.c₂ * exp (-p.α₂ * (2*u-z+ξ/4)))

def den (p : Params) (ξ L z : ℝ) := raw p ξ L z (z^2/(2*ξ))

theorem raw_pos (p : Params) (ξ L z u : ℝ) : 0 < raw p ξ L z u := by
  have := p.hc₁
  have := p.hc₂
  unfold raw
  positivity

theorem den_pos (p : Params) (ξ L z : ℝ) : 0 < den p ξ L z := raw_pos _ _ _ _ _

end AppendixB.Binary
