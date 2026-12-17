import EBitChart

/-! Raw two-variable chart estimates for the two radii and both
neighboring means. The right-side input includes the nonlinear
spacing chart and is never replaced by an independent variable. -/
noncomputable section
namespace AppendixE.Lane.Geometry
open Sign End.Ref
set_option maxHeartbeats 2800000

inductive Kind where | plus | minus | forward | backward
structure Charts where
  plus : Grid
  minus : Grid
  forward : Grid
  backward : Grid

def target (s : ℝ) : Kind → ℝ
  | .plus => R s
  | .minus => R (-s)
  | .forward => N s
  | .backward => -N (-s)

def atlas (i : Axis) (q : Charts) : Kind → Model
  | .plus => (format i).radius (input i) q.plus
  | .minus => (format i).radius ((input i).map Ball.neg) q.minus
  | .forward => (format i).next (input i) ((format i).radius (input i) q.plus) q.forward
  | .backward =>
    let t := (input i).map Ball.neg
    ((format i).next t ((format i).radius t q.minus) q.backward).map Ball.neg

def atlasCheck (e : ℤ) (a : Kind → Model) :=
  Model.tight (a .plus) e && Model.tight (a .minus) e &&
    Model.tight (a .forward) e && Model.tight (a .backward) e

theorem atlas_valid {x y : ℝ} (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (i : Axis) (q : Charts) (j : Kind) :
    (format i).Valid x y (atlas i q j) (target (realInput x y i) j) := by
  have h := input_valid hx hy i
  cases j with
  | plus => exact h.radius q.plus
  | minus => exact h.neg.radius q.minus
  | forward => exact h.next (h.radius q.plus) q.forward
  | backward => exact (h.neg.next (h.neg.radius q.minus) q.backward).neg

theorem atlas_certified {x y : ℝ} (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    {i : Axis} {q : Charts} {e : ℤ} (h : atlasCheck e (atlas i q)) (j : Kind) :
    Certified (format i) x y (atlas i q j) (target (realInput x y i) j) e := by
  apply (atlas_valid hx hy i q j).tight
  unfold atlasCheck at h
  simp only [Bool.and_eq_true] at h
  cases j with
  | plus => exact h.1.1.1
  | minus => exact h.1.1.2
  | forward => exact h.1.2
  | backward => exact h.2

#print axioms atlas_certified
end AppendixE.Lane.Geometry
