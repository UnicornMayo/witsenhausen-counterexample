import ELaneSeries
import EHCNormalize

/-! Exponential evaluation on packed Chebyshev models. Rounded
integer division is used for all Taylor coefficients. The residual
allowance uses the computed norm of the reduced argument. -/
noncomputable section
namespace AppendixE.Lane
open Series.Numeric
set_option maxHeartbeats 3250000
set_option maxRecDepth 9000

def Format.sub (F : Format) (a b : Model) := F.plus a (b.map Ball.neg)
def Format.power (F : Format) (a : Model) : ℕ → Model
  | 0 => F.int 1
  | 1 => a
  | n+2 => F.prod (F.power a (n+1)) a
def Format.squares (F : Format) (a : Model) : ℕ → Model
  | 0 => a
  | n+1 => let b := F.squares a n; F.prod b b
def Format.blockSum (F : Format) (a : Model) (i : ℕ) : ℕ → Model
  | 0 => F.int 0
  | j+1 => F.plus (F.blockSum a i j) (F.divide (F.power a j) (j+i).factorial)
def Format.horner (F : Format) (a : Model) :=
  let w := F.prod (F.power a 4) a
  let step := fun (b : Model) (i : ℕ) => F.plus (F.prod b w) (F.blockSum a i 5)
  let b := F.divide (F.int 1) (20:ℕ).factorial
  step (step (step (step b 15) 10) 5) 0

def Format.expError (F : Format) (r : ℤ) : ℤ :=
  -((-(3*r^21))/(F.D^20*((21:ℕ).factorial:ℤ)))
def Format.expSmall (F : Format) (a : Model) : Model := do
  let b ← a
  if F.full b ≤ F.D then Format.extend (F.horner a) (F.expError (F.full b)) else none

def Format.scalarBox (F : Format) (b : R) : Model :=
  if |b.midpoint F.D| < cap F.w then some (F.enclosure b) else none
def Format.expAt (F : Format) (a : Model) (p : ℤ × R) (k : ℕ) : Model :=
  let b := F.sub a (F.scalarBox (.point p.1))
  let t := F.expSmall (F.coef 1 k b)
  F.prod (F.squares t k) (F.scalarBox p.2)
def Format.expTaylor (F : Format) (a : Model) (i k : ℕ) : Model :=
  match expRows[i]? with
  | none => none
  | some p => F.expAt a p k

variable {F : Format} {x y s t : ℝ} {a b : Model}

theorem Format.Valid.sub (ha : F.Valid x y a s) (hb : F.Valid x y b t) :
    F.Valid x y (F.sub a b) (s-t) := ha.plus hb.neg

theorem Format.Valid.nat (n : ℕ) : F.Valid x y (F.int n) n := by
  simpa only [Int.cast_natCast] using Format.Valid.int (F:=F) (x:=x) (y:=y) n

theorem Format.Valid.one : F.Valid x y (F.int 1) 1 := by
  simpa only [Int.cast_one] using Format.Valid.int (F:=F) (x:=x) (y:=y) 1

theorem Format.Valid.power (ha : F.Valid x y a s) (n : ℕ) :
    F.Valid x y (F.power a n) (s^n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Format.power,pow_zero];exact one
  | one => rw [Format.power,pow_one];exact ha
  | more n _ ih => rw [Format.power,pow_succ];exact ih.prod ha

theorem Format.Valid.squares (ha : F.Valid x y a s) (k : ℕ) :
    F.Valid x y (F.squares a k) (s^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [Format.squares] using ha
  | succ k ih =>
    rw [Format.squares,pow_succ,pow_mul,sq]
    exact ih.prod ih

theorem Format.Valid.blockSum (ha : F.Valid x y a s) (i n : ℕ) :
    F.Valid x y (F.blockSum a i n) (∑ j ∈ Finset.range n, s^j / ((j+i).factorial:ℝ)) := by
  induction n with
  | zero =>
    rw [Format.blockSum,Finset.range_zero,Finset.sum_empty]
    simpa only [Int.cast_zero] using Format.Valid.int (F:=F) (x:=x) (y:=y) 0
  | succ j ih =>
    rw [Format.blockSum,Finset.sum_range_succ]
    exact ih.plus ((ha.power _).divide _)

theorem Format.Valid.horner (ha : F.Valid x y a s) :
    F.Valid x y (F.horner a) (Fit.Ball.horner s) := by
  have hw := (ha.power 4).prod ha
  have h₀ := (Format.Valid.one (F:=F) (x:=x) (y:=y)).divide (20:ℕ).factorial
  have h₁ := (h₀.prod hw).plus (ha.blockSum 15 5)
  have h₂ := (h₁.prod hw).plus (ha.blockSum 10 5)
  have h₃ := (h₂.prod hw).plus (ha.blockSum 5 5)
  exact (h₃.prod hw).plus (ha.blockSum 0 5)

theorem Format.expError_le (F : Format) (r : ℤ) :
    Fit.Ball.expense ((r:ℝ)/F.D)*F.D ≤ (F.expError r:ℝ) := by
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have hh : 3*(r:ℝ)^21 ≤ (F.D:ℝ)^20*((21:ℕ).factorial:ℝ)*(F.expError r:ℝ) := by
    have h : 3*r^21 ≤ F.D^20*((21:ℕ).factorial:ℤ)*F.expError r :=
      ceil_le _ _ (by have := F.dpos;positivity)
    exact_mod_cast h
  unfold Fit.Ball.expense;field_simp
  linarith only [hh]

theorem Format.Valid.expSmall (ha : F.Valid x y a s) :
    F.Valid x y (F.expSmall a) (Real.exp s) := by
  cases a with
  | none => exact fail
  | some p =>
    simp only [Format.expSmall,Option.bind_eq_bind,Option.bind]
    split
    next h =>
      have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
      have hh := Fit.Ball.small_exp ((le_div_iff₀ hd).mpr (some.mp ha).real_bound)
        ((div_le_one hd).mpr (by exact_mod_cast h))
      exact ha.horner.extend ((mul_le_mul_of_nonneg_right hh hd.le).trans (F.expError_le _))
    exact fail

theorem Format.Valid.scalarBox {b : R} (h : Hit b t) :
    F.Valid x y (F.scalarBox b) t := by
  unfold Format.scalarBox
  split
  next hh => exact some.mpr (Format.Holds.enclosure h hh)
  exact fail

theorem Format.Valid.expAt (ha : F.Valid x y a s) {p : ℤ × R}
    (h : Hit p.2 (Real.exp (Series.Numeric.val p.1))) (k : ℕ) :
    F.Valid x y (F.expAt a p k) (Real.exp s) := by
  have hh := (((ha.sub (scalarBox (Series.Numeric.point p.1))).coef 1 k).expSmall.squares k).prod (scalarBox h)
  rw [Fit.Ball.exp_scale (N:=2^k) (by positivity) s (Series.Numeric.val p.1)]
  simpa only [Int.cast_one,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_mul_eq_div] using! hh

theorem Format.Valid.expTaylor (ha : F.Valid x y a s) (i k : ℕ) :
    F.Valid x y (F.expTaylor a i k) (Real.exp s) := by
  unfold Format.expTaylor
  split
  · exact fail
  next p h => exact ha.expAt (exp_checked (List.mem_of_getElem? h)) k

#print axioms Format.Valid.expTaylor
end AppendixE.Lane
