import ELaneOps
import EBitDiv

/-! The finite arithmetic of the two Taylor recurrences. The
interpreter retains only the most recent two coefficients. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Loop
set_option maxHeartbeats 230000

def Format.divide (F : Format) (a : Model) (i : ℕ) : Model := do
  let p ← a
  if F.divOK p i then some (F.divNat p i) else none

def Format.iter (F : Format) (a b : Model) : ℕ → Model × Model
  | 0 => (F.int 1, a)
  | i+1 =>
    let v := F.iter a b i
    (v.2, F.divide (F.plus (F.prod a v.2) (F.prod b v.1)) (i+2))

def Format.term (F : Format) (a b : Model) (i : ℕ) := (F.iter a b i).1

def Format.sum (F : Format) (a b : Model) (k : ℕ) : ℕ → Model
  | 0 => F.int 0
  | i+1 => F.plus (F.sum a b k i) (F.divide (F.term a b i) (i+k+1))

variable {F : Format} {x y s t : ℝ} {a b : Model} {i n k : ℕ}

theorem Format.Valid.divide (ha : F.Valid x y a s) (i : ℕ) :
    F.Valid x y (F.divide a i) (s/i) := by
  cases a with
  | none => exact fail
  | some p =>
    simp only [Format.divide,Option.bind_eq_bind,Option.bind]
    split
    next h => exact some.mpr ((some.mp ha).divNat h)
    exact fail

theorem Format.trace (F : Format) (x y : ℝ) (a b : Model) (n : ℕ) :
    Trace (F.Valid x y) a b (F.term a b) n := by
  constructor
  · rw [Format.term,Format.iter]; simpa only [Int.cast_one] using (Format.Valid.int (F:=F) (x:=x) (y:=y) 1)
  · intro s hs; exact hs
  intro i _ t ht u hu z hz v hv
  exact ((ht.prod hz).plus (hu.prod hv)).divide (i+2)

theorem Format.fold (F : Format) (x y : ℝ) (a b : Model) (n k : ℕ) :
    Fold (F.Valid x y) (F.term a b) (F.sum a b k) n (momTerm k) := by
  constructor
  · rw [Format.sum]; simpa only [Int.cast_zero] using (Format.Valid.int (F:=F) (x:=x) (y:=y) 0)
  intro i _ u hu v hv
  simp only [momTerm,Format.sum]
  simpa only [Nat.cast_add,Nat.cast_one] using hu.plus (hv.divide (i+k+1))

theorem Format.partial_sum (ha : F.Valid x y a s) (hb : F.Valid x y b t) (k n : ℕ) :
    F.Valid x y (F.sum a b k (n+1)) (Series.value (Series.Thermal.P s t) n k) := by
  have hh := Trace.sum (C:=F.Valid x y) (s:=F.sum a b k) (f:=momTerm k) (F.trace x y a b n) ha hb (F.fold x y a b n k)
  simpa only [momTerm,Series.value] using hh

#print axioms Format.trace
#print axioms Format.partial_sum
end AppendixE.Lane
