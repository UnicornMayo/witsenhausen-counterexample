import EBitDown
import EHCBridge
import EFitLoopMoment

/-! Checked arithmetic on packed approximations. An unsuccessful
operation propagates none. Only a concrete 'some' result ever
produces a real inequality. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Loop
set_option maxHeartbeats 1800000

abbrev Model := Option Ball

def Format.Valid (F : Format) (x y : ℝ) (a : Model) (s : ℝ) :=
  ∀ b, a = some b → F.Holds x y b s

def Format.plus (F : Format) (a b : Model) : Model := do
  let p ← a
  let q ← b
  if F.size p+F.size q < cap F.w then some (p.add q) else none

def Format.prod (F : Format) (a b : Model) : Model := do
  let p ← a
  let q ← b
  if F.safe p q then some (F.mul p q) else none

def Format.coef (F : Format) (c : ℤ) (k : ℕ) (a : Model) : Model := do
  let p ← a
  if F.downOK k ∧ |c| * F.size p < cap F.w then some (F.scalar c k p) else none

def Format.int (F : Format) (u : ℤ) : Model :=
  if |u*F.D| < cap F.w then some (F.constant (u*F.D) 0) else none

def Format.extend (a : Model) (r : ℤ) : Model := a.map (fun p => p.widen r)

def Format.check (F : Format) (a : Model) (c : ℤ) : Bool :=
  match a with
  | none => false
  | some p => decide (F.full p ≤ c)

variable {F : Format} {x y s t : ℝ} {a b : Model}

theorem Format.Valid.some {p : Ball} : F.Valid x y (Option.some p) s ↔ F.Holds x y p s := by
  simp [Format.Valid]

theorem Format.Valid.fail : F.Valid x y none s := by simp [Format.Valid]

theorem Format.Valid.int (u : ℤ) : F.Valid x y (F.int u) u := by
  unfold Format.int
  split
  next h => exact some.mpr (Format.Holds.whole h)
  exact fail

theorem Format.Valid.plus (ha : F.Valid x y a s) (hb : F.Valid x y b t) :
    F.Valid x y (F.plus a b) (s+t) := by
  cases a with
  | none => exact fail
  | some p =>
    cases b with
    | none => exact fail
    | some q =>
      simp only [Format.plus,Option.bind_eq_bind,Option.bind]
      split
      next h => exact some.mpr ((some.mp ha).add (some.mp hb) h)
      exact fail

theorem Format.Valid.prod (ha : F.Valid x y a s) (hb : F.Valid x y b t) :
    F.Valid x y (F.prod a b) (s*t) := by
  cases a with
  | none => exact fail
  | some p =>
    cases b with
    | none => exact fail
    | some q =>
      simp only [Format.prod,Option.bind_eq_bind,Option.bind]
      split
      next h => exact some.mpr ((some.mp ha).mul (some.mp hb) h)
      exact fail

theorem Format.Valid.coef (ha : F.Valid x y a s) (c : ℤ) (k : ℕ) :
    F.Valid x y (F.coef c k a) ((c:ℝ)/2^k*s) := by
  cases a with
  | none => exact fail
  | some p =>
    simp only [Format.coef,Option.bind_eq_bind,Option.bind]
    split
    next h => exact some.mpr ((some.mp ha).scalar c h.1 h.2)
    exact fail

theorem Format.Valid.neg (ha : F.Valid x y a s) : F.Valid x y (a.map Ball.neg) (-s) := by
  cases a with
  | none => exact fail
  | some p => exact some.mpr (some.mp ha).neg

theorem Format.Valid.extend (ha : F.Valid x y a s) {r : ℤ} (h : |t-s| * F.D ≤ (r:ℝ)) :
    F.Valid x y (Format.extend a r) t := by
  cases a with
  | none => exact fail
  | some p => exact some.mpr ((some.mp ha).widen h)

theorem Format.Valid.bound (ha : F.Valid x y a s) {c : ℤ} (hc : F.check a c) :
    |s| ≤ (c:ℝ)/F.D := by
  cases a with
  | none => contradiction
  | some p =>
    have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
    have hv := (some.mp ha).bound
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast,abs_of_pos hd] at hv
    exact (le_div_iff₀ hd).mpr (hv.trans (Int.cast_le.mpr (of_decide_eq_true hc)))

#print axioms Format.Valid.prod
#print axioms Format.Valid.bound
end AppendixE.Lane
