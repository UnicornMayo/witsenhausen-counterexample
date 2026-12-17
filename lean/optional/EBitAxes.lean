import EBitAxis0
import EBitAxis1
import EBitAxis2
import EBitAxis3

/-! The four signed input axes for the three faces, with the inner
left reference evaluated at the reflected mean. The terminal face
has exactly the same two input axes as the outer face. -/
noncomputable section
namespace AppendixE.Lane.Geometry
open Fit.Compare
open Fit.Ball (unit)
set_option maxHeartbeats 2500000

def hints : Axis → Charts
  | .innerZ => hints0
  | .innerY => hints1
  | .outerZ => hints2
  | .outerY => hints3

def raw (a : Axis) := atlas a (hints a)

theorem all_axes {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) (a : Axis) (j : Kind) :
    Certified (format a) x y (raw a j) (target (realInput x y a) j) (10^12) := by
  cases a with
  | innerZ => exact axis0 hx hy j
  | innerY => exact axis1 hx hy j
  | outerZ => exact axis2 hx hy j
  | outerY => exact axis3 hx hy j

def axis (f : Face) (right : Bool) : Axis :=
  if f = .inner then if right then .innerY else .innerZ
  else if right then .outerY else .outerZ

def mean (x y : ℝ) (f : Face) (right : Bool) :=
  if right then (edge f x y).w else (edge f x y).z

def argument (x y : ℝ) (f : Face) (right : Bool) :=
  if right then (edge f x y).w
  else if f = .inner then -(edge f x y).z else (edge f x y).z

theorem realInput_axis (x y : ℝ) (f : Face) (right : Bool) :
    realInput x y (axis f right) = mean x y f right := by
  cases f <;> cases right <;> rfl

theorem liftArg_axis (x y : ℝ) (f : Face) (right : Bool) :
    liftArg x y (axis f right) = argument x y f right := by
  cases f <;> cases right <;> rfl

theorem all_faces {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit)
    (f : Face) (right : Bool) :
    let a := axis f right
    (∀ j : Kind, Certified (format a) x y (raw a j) (target (mean x y f right) j) (10^12)) ∧
    (∀ (i : Point) (j : Field), Certified scalar (normAxis x y a) 0
      (scalarModel a i j) (value (argument x y f right) i j) (10^13)) := by
  rw [←realInput_axis,←liftArg_axis]
  exact ⟨all_axes hx hy _,lift_certified hx hy _⟩

#print axioms all_faces
end AppendixE.Lane.Geometry
