import ARisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
noncomputable section
namespace MainPaper.Local
open MeasureTheory

structure Scheme where
  a₀ : ℝ
  r : ℝ → ℝ
  v : ℝ → ℝ
  F : ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ
  Ψ : ℝ → ℝ → ℝ → ℝ

def Scheme.ℓ (c : Scheme) (z : ℝ) := - c.r (-z)

structure Scheme.Valid (c : Scheme) : Prop where
  nonneg : 0 ≤ c.a₀
  penalty : ∀ z t, 0 ≤ c.D z t
  ref_zero : ∀ z, c.D z (c.r z) = 0
  even : ∀ z x, c.F (-z) (-x) = c.F z x
  transfer : ∀ z p q, c.Ψ (-z) (-q) (-p) = -c.Ψ z p q

/-- L and R denote the correction functions after the neighboring action
and any mass ratio or missing-neighbor choice have been supplied. L uses
the reflected coordinate; all such choices may vary with the group. -/
structure Group where
  z : ℝ
  p : ℝ
  q : ℝ
  L : ℝ → ℝ
  R : ℝ → ℝ

variable (G : Measure ℝ) (c : Scheme)

def T (z p q : ℝ) (δ : ℝ → ℝ) :=
  c.v z + (∫ x in c.r z..q, c.F z x ∂G) + (∫ x in p..q, δ x ∂G) -
    c.a₀*c.D z q + c.Ψ z p q

def left (u : Group) := T G c (-u.z) (-u.q) (-u.p) u.L
def right (u : Group) := T G c u.z u.p u.q u.R

def localCost (u : Group) :=
  (∫ x in u.p..u.q, c.F u.z x + u.R x + u.L (-x) ∂G) -
    c.a₀ * (c.D (-u.z) (-u.p) + c.D u.z u.q)

def reference (z : ℝ) := ∫ x in c.ℓ z..c.r z, c.F z x ∂G

structure FiniteTerms (u : Group) : Prop where
  first : IntervalIntegrable (c.F u.z) G u.p (c.ℓ u.z)
  mid : IntervalIntegrable (c.F u.z) G (c.ℓ u.z) (c.r u.z)
  last : IntervalIntegrable (c.F u.z) G (c.r u.z) u.q
  right : IntervalIntegrable u.R G u.p u.q
  left : IntervalIntegrable u.L G (-u.q) (-u.p)
end MainPaper.Local
