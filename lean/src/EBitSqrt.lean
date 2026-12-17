import EBitInverse
import EFitIntRoot

/-! A radical-free test for the square root of a function represented by
a packed ball. The trial grid must be uniformly positive. Two integer
divisions propose the radius. The quadratic comparison verifies it. -/
noncomputable section
namespace AppendixE.Lane
open Sign Bit Pack
open Fit.Ball (Close)
set_option maxHeartbeats 2200000

def Format.sqrtRadius (F : Format) (a : Ball) (q : Grid) : ℤ :=
  let t := F.ofGrid q
  let e := F.res t t a
  let m := 4*Fit.Ball.lower q 0
  let r := Int.neg ((-e)/m)
  Int.neg ((-e)/(2*m-r))

def Format.sqrtTest (F : Format) (a : Ball) (q : Grid) (m r : ℤ) : Prop :=
  F.gridOK q ∧ F.resOK (F.ofGrid q) (F.ofGrid q) a ∧ 0 ≤ r ∧ r ≤ m ∧
    F.res (F.ofGrid q) (F.ofGrid q) a ≤ r*(2*m-r)

instance (F : Format) (a : Ball) (q : Grid) (m r : ℤ) :
    Decidable (F.sqrtTest a q m r) := by unfold Format.sqrtTest; infer_instance

def Format.sqrt (F : Format) (a : Model) (q : Grid) : Model := do
  let p ← a
  let r := F.sqrtRadius p q
  if F.sqrtTest p q (4*Fit.Ball.lower q 0) r then some ((F.ofGrid q).widen r) else none

variable {F : Format} {a : Ball} {x y s : ℝ} {q : Grid} {m r : ℤ}

theorem Format.grid_lower (F : Format) (q : Grid) (x y : ℝ) :
    (↑(4*Fit.Ball.lower q 0:ℤ):ℝ)/F.D ≤ F.gridReal q x y := by
  have hh := (Fit.Ball.Holds.exact q F.D x y).floor F.dpos le_rfl
  rw [Format.gridReal]
  unfold Fit.Ball.value at hh
  push_cast
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem Format.Holds.sqrt_grid (ha : F.Holds x y a s)
    (h : F.sqrtTest a q m r) (hm : (m:ℝ)/F.D ≤ F.gridReal q x y) :
    F.Holds x y ((F.ofGrid q).widen r) (Real.sqrt s) := by
  obtain ⟨hq,hs,hr,hr',he⟩ := h
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have ht : F.Holds x y (F.ofGrid q) (F.gridReal q x y) := hq.holds
  have hu := (ht.res ht ha hs).symm
  rw [←sq] at hu
  apply hq.widen
  refine hu.root (div_nonneg (by exact_mod_cast hr) hd.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast hr') hd.le) hm ?_
  have hx : (F.res (F.ofGrid q) (F.ofGrid q) a:ℝ) ≤ r*(2*(m:ℝ)-r) := by exact_mod_cast he
  field_simp
  linarith only [hx]

theorem Format.Valid.sqrt {a : Model} (ha : F.Valid x y a s) (q : Grid) :
    F.Valid x y (F.sqrt a q) (Real.sqrt s) := by
  cases a with
  | none => exact fail
  | some p =>
    simp only [Format.sqrt,Option.bind_eq_bind,Option.bind]
    split
    next h => exact some.mpr ((some.mp ha).sqrt_grid h (F.grid_lower q x y))
    exact fail

#print axioms Format.grid_lower
#print axioms Format.Holds.sqrt_grid
#print axioms Format.Valid.sqrt
end AppendixE.Lane
