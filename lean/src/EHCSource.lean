import EHCBudget

/-! Real gap d and log ratio L to the packed derivatives. The
choice of expansion point is arbitrary among the verified rows.
It need not coincide with a rounded midpoint of either input. -/
noncomputable section
namespace AppendixE.Lane
open Series.Numeric
set_option maxHeartbeats 680000
set_option maxRecDepth 10000

def Format.hA (F : Format) (e : Arg) (l : Model) :=
  F.scaleRange (R.point e.d).inv
    (F.plus (F.interval (R.point e.l)) (l.map Ball.neg))

def Format.hB (F : Format) (e : Arg) (d : Model) :=
  let u := F.scaleRange (R.point e.d).inv d
  F.plus (F.prod u u) (F.int (-1))

def Format.hGap (F : Format) (d : Model) :=
  F.check (F.plus d (F.int (-8))) (7*F.D)

def Format.hRow (F : Format) (e : Arg) (T : List R) (k : ℕ) (d l : Model) : Model :=
  if Series.Numeric.D ≤ e.d ∧ k < 6 ∧ F.hGap d then
    F.hGate (F.hA e l) (F.hB e d) e T k
  else none

def Format.heatAt (F : Format) (j k : ℕ) (d l : Model) : Model :=
  match rows[j]? with
  | none => none
  | some p => F.hRow p.1 p.2 k d l

variable {F : Format} {x y d l : ℝ} {a b : Model} {e : Arg} {T : List R}

theorem Format.Valid.hA (hl : F.Valid x y b l) (hD : 1 ≤ Series.Numeric.val e.d) :
    F.Valid x y (F.hA e b) ((Series.Numeric.val e.l-l)/Series.Numeric.val e.d) := by
  rw [div_eq_mul_one_div,sub_eq_add_neg]
  exact ((interval (point e.l)).plus hl.neg).scaleInterval ((point e.d).inv hD)

theorem Format.Valid.hB (hd : F.Valid x y a d) (hD : 1 ≤ Series.Numeric.val e.d) :
    F.Valid x y (F.hB e a) ((d/Series.Numeric.val e.d)^2-1) := by
  have hu := hd.scaleInterval ((point e.d).inv hD)
  rw [div_eq_mul_one_div,sq,sub_eq_add_neg]
  have hh : F.Valid x y (F.int (-1)) (-1) := by
    simpa only [Int.cast_neg,Int.cast_one] using (Format.Valid.int (F:=F) (x:=x) (y:=y) (-1))
  exact (hu.prod hu).plus hh

theorem Format.Valid.hGap (hd : F.Valid x y a d) (hg : F.hGap a) : 0 < d := by
  have hp : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have hh := (hd.plus (int (-8))).bound hg
  rw [Int.cast_mul,mul_div_cancel_right₀ _ hp.ne'] at hh
  norm_num at hh
  linarith only [(abs_le.mp hh).1]

attribute [local irreducible] Format.hGate Format.Valid

theorem Format.Valid.hRow (hd : F.Valid x y a d) (hl : F.Valid x y b l)
    (h : e.Verified T) (k : ℕ) :
    F.Valid x y (F.hRow e T k a b) (Series.heat d l k) := by
  unfold Format.hRow
  split
  next hc =>
    have he : 1 ≤ Series.Numeric.val e.d := val_D.ge.trans (val_le hc.1)
    exact hGate h he hc.2.1 (hd.hGap hc.2.2) (hl.hA he) (hd.hB he)
  exact fail

theorem Format.Valid.heatAt (hd : F.Valid x y a d) (hl : F.Valid x y b l) (j k : ℕ) :
    F.Valid x y (F.heatAt j k a b) (Series.heat d l k) := by
  unfold Format.heatAt
  split
  · exact fail
  next p hp =>
    have hh : p ∈ rows := List.mem_of_getElem? hp
    exact hd.hRow hl (all_checked p hh) k

#print axioms Format.Valid.heatAt
end AppendixE.Lane
