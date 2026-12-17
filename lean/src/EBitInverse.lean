import EBitResidual
import ELaneOps

/-! Reciprocal and logarithm from real grid hints. The signed complex
products are assessed by a single residual on the squared scale. -/
noncomputable section
namespace AppendixE.Lane
open Sign Bit Pack
open Fit.Ball (Close)
set_option maxHeartbeats 2100000

def Format.gridReal (F : Format) (q : Grid) (x y : ℝ) := 4*surface x y 0 q / F.D

def Format.hint (F : Format) (q : Grid) : Model :=
  if F.gridOK q then some (F.ofGrid q) else none

def Format.unitRadius (F : Format) (a b : Ball) (v : ℤ) : ℤ :=
  let e := F.res a b F.one
  Int.neg ((-(e*v))/(F.D^2-e))

def Format.inv (F : Format) (a : Model) (q : Grid) : Model := do
  let p ← a
  let t := F.ofGrid q
  if F.gridOK q ∧ F.unitOK p t then some (t.widen (F.unitRadius p t (F.size t))) else none

def Format.log (F : Format) (a b : Model) (q : Grid) : Model := do
  let p ← a
  let t ← b
  if F.gridOK q ∧ F.unitOK p t then
    some ((F.ofGrid q).widen (F.unitRadius p t F.D))
  else none

variable {F : Format} {a b : Ball} {x y s t : ℝ} {q : Grid}

theorem Format.Valid.hint (q : Grid) : F.Valid x y (F.hint q) (F.gridReal q x y) := by
  unfold Format.hint
  split
  next h => exact some.mpr h.holds
  exact fail

theorem Format.gridOK.widen (hq : F.gridOK q) {r : ℤ}
    (h : Close s (F.gridReal q x y) ((r:ℝ)/F.D)) :
    F.Holds x y ((F.ofGrid q).widen r) s := by
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  exact hq.holds.widen ((le_div_iff₀ hd).mp h)

theorem Format.gridOK.bound (hq : F.gridOK q) (x y : ℝ) :
    |F.gridReal q x y| ≤ (F.size (F.ofGrid q):ℝ)/F.D := by
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  apply (le_div_iff₀ hd).mpr
  simpa only [Format.full,Format.ofGrid,Format.gridReal,add_zero] using
    (hq.holds (x:=x) (y:=y)).real_bound

theorem Format.unitOK.radius (h : F.unitOK a b) (v : ℤ) :
    ((F.res a b F.one:ℝ)/(F.D:ℝ)^2)*((v:ℝ)/F.D)/(1-(F.res a b F.one:ℝ)/(F.D:ℝ)^2)
      ≤ (F.unitRadius a b v:ℝ)/F.D := by
  let e := F.res a b F.one
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have hc : (e:ℝ)*v ≤ ((F.D:ℝ)^2-e)*F.unitRadius a b v := by
    have ht : e*v ≤ (F.D^2-e)*F.unitRadius a b v := ceil_le _ _ (sub_pos.mpr h.2.2)
    exact_mod_cast ht
  rw [div_le_iff₀ (sub_pos.mpr h.lt_one)]
  unfold e at hc
  field_simp
  linarith only [hc]

theorem Format.Holds.inv_grid (ha : F.Holds x y a s) (hq : F.gridOK q)
    (h : F.unitOK a (F.ofGrid q)) :
    F.Holds x y ((F.ofGrid q).widen (F.unitRadius a (F.ofGrid q) (F.size (F.ofGrid q)))) s⁻¹ := by
  apply hq.widen
  exact ((ha.unit hq.holds h).inv h.lt_one (hq.bound x y)).mono (h.radius _)

theorem Format.Holds.log_grid (ha : F.Holds x y a s) (hq : F.gridOK q)
    (hb : F.Holds x y b (Real.exp (-(F.gridReal q x y)))) (h : F.unitOK a b) :
    F.Holds x y ((F.ofGrid q).widen (F.unitRadius a b F.D)) (Real.log s) := by
  have hd : (F.D:ℝ) ≠ 0 := by exact_mod_cast F.dpos.ne'
  apply hq.widen
  exact ((ha.unit hb h).log h.lt_one).mono (by
    simpa only [div_self hd,mul_one] using h.radius F.D)

theorem Format.Valid.inv {a : Model} (ha : F.Valid x y a s) (q : Grid) :
    F.Valid x y (F.inv a q) s⁻¹ := by
  cases a with
  | none => exact fail
  | some p =>
    simp only [Format.inv,Option.bind_eq_bind,Option.bind]
    split
    next h => exact some.mpr ((some.mp ha).inv_grid h.1 h.2)
    exact fail

theorem Format.Valid.log {a b : Model} (ha : F.Valid x y a s)
    (hb : F.Valid x y b (Real.exp (-(F.gridReal q x y)))) :
    F.Valid x y (F.log a b q) (Real.log s) := by
  cases a with
  | none => exact fail
  | some p =>
    cases b with
    | none => exact fail
    | some t =>
      simp only [Format.log,Option.bind_eq_bind,Option.bind]
      split
      next h => exact some.mpr ((some.mp ha).log_grid h.1 (some.mp hb) h.2)
      exact fail

#print axioms Format.Valid.hint
#print axioms Format.Valid.inv
#print axioms Format.Valid.log
end AppendixE.Lane
