import EBitSqrt
import ELaneSeries
import EFitClosed

/-! Two certified square roots suffice to evaluate the nominal radius and
the unique successor. Their scale factors are rational. -/
noncomputable section
namespace AppendixE.Lane
open Sign Set End.Ref
set_option maxHeartbeats 2600000

def Format.scaleZ (F : Format) (i : ℤ) (a : Model) := F.coef i 0 a
def Format.frac (F : Format) (i : ℤ) (j : ℕ) := F.divide (F.int i) j
def Format.ratio106 (F : Format) (a : Model) := F.divide (F.scaleZ 5 a) 106

def Format.radius (F : Format) (a : Model) (q : Grid) :=
  let t := F.ratio106 (F.plus a (F.frac 34 5))
  F.plus (F.frac 561 250) (F.sqrt (F.plus (F.int 1) (F.prod t t)) q)

def Format.next (F : Format) (a r : Model) (q : Grid) :=
  let t := F.plus (F.plus a r) (F.frac (-1139) 250)
  let h := F.ratio106 t
  let s := F.sqrt (F.plus (F.frac 11211 11236) (F.prod h h)) q
  F.plus (F.divide (F.scaleZ 11236 (F.plus t s)) 11211) (F.frac 34 5)

def Model.tight (a : Model) (e : ℤ) : Bool :=
  match a with
  | none => false
  | some p => decide (p.r ≤ e)

variable {F : Format} {x y s : ℝ} {a r : Model}

theorem Format.Valid.scaleZ (ha : F.Valid x y a s) (i : ℤ) :
    F.Valid x y (F.scaleZ i a) (i*s) := by
  simpa only [Format.scaleZ,pow_zero,div_one] using ha.coef i 0

theorem Format.Valid.frac (i : ℤ) (j : ℕ) :
    F.Valid x y (F.frac i j) ((i:ℝ)/j) := (Format.Valid.int i).divide j

theorem Format.Valid.ratio106 (ha : F.Valid x y a s) :
    F.Valid x y (F.ratio106 a) (s*5/106) := by
  simpa only [Format.ratio106,Int.cast_ofNat,Nat.cast_ofNat,mul_comm (5:ℝ)] using (ha.scaleZ 5).divide 106

theorem Format.Valid.radius (ha : F.Valid x y a s) (q : Grid) :
    F.Valid x y (F.radius a q) (R s) := by
  have ht := (ha.plus (Format.Valid.frac 34 5)).ratio106
  have hh := (Format.Valid.frac (F:=F) 561 250).plus
    (((Format.Valid.int 1).plus (ht.prod ht)).sqrt q)
  convert hh using 1
  · rfl
  unfold R
  push_cast
  congr 2 <;> ring

theorem Format.Valid.next (ha : F.Valid x y a s) (hr : F.Valid x y r (R s)) (q : Grid) :
    F.Valid x y (F.next a r q) (N s) := by
  have ht := (ha.plus hr).plus (Format.Valid.frac (-1139) 250)
  have hh := ht.ratio106
  have hs := ((Format.Valid.frac 11211 11236).plus (hh.prod hh)).sqrt q
  have hv := (((ht.plus hs).scaleZ 11236).divide 11211).plus (Format.Valid.frac 34 5)
  convert hv using 1
  · rfl
  rw [←Fit.Compare.successor_formula]
  unfold Fit.Compare.successor
  push_cast
  ring_nf

theorem Format.Valid.tight {e : ℤ} (ha : F.Valid x y a s)
    (he : Model.tight a e) :
    ∃ p : Ball, a=Option.some p ∧ p.r ≤ e ∧ F.Holds x y p s := by
  cases a with
  | none => contradiction
  | some p => exact ⟨p,rfl,of_decide_eq_true he,some.mp ha⟩

#print axioms Format.Valid.radius
#print axioms Format.Valid.next
end AppendixE.Lane
