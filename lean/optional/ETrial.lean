import ETrialHints
import ELaneMoment
import EEndReference

/-! A concrete reference moment calculation. The mean runs over the
whole outer interval. The proposed square root and moment tables
are only hints. All residuals are recomputed as exact integers. -/
noncomputable section
namespace AppendixE.Lane.Trial
open Sign Set End.Ref
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
def F : Format := ⟨240,32,0,92⟩
def z := F.hint state
def t := F.divide (F.plus (F.prod (F.int 5) z) (F.int 34)) 106
def d := F.plus (F.divide (F.int 561) 250)
    (F.sqrt (F.plus (F.int 1) (F.prod t t)) root)
def result (j : ℕ) := F.core z d j
def target : ℕ → Grid
  | 0 => target0
  | 1 => target1
  | 2 => target2
  | 3 => target3
  | _ => target4

theorem selected {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    F.Valid x 0 z (8.5+8.5*x) := by
  have he : F.gridReal state x 0 = 8.5+8.5*x := by
    norm_num [Format.gridReal,state,surface,series,Cheb.one hx,F,Format.D]
    ring
  rw [←he]
  exact Format.Valid.hint _

theorem width {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    F.Valid x 0 d (R (8.5+8.5*x)) := by
  have c (n : ℤ) := Format.Valid.int (F:=F) (x:=x) (y:=0) n
  have hr : F.Valid x 0 t (((8.5+8.5*x)+6.8)*5/106) := by
    have hh := (((c 5).prod (selected hx)).plus (c 34)).divide 106
    convert hh using 1 <;> try rfl
    push_cast
    ring
  have hh := ((c 561).divide 250).plus (((c 1).plus (hr.prod hr)).sqrt root)
  unfold R
  convert hh using 1 <;> try rfl
  push_cast
  ring_nf

theorem calculated {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (j : ℕ) :
    F.Valid x 0 (result j) (Series.moments (8.5+8.5*x) (8.5+8.5*x) (R (8.5+8.5*x)) j) :=
  (selected hx).core (width hx) j

#print axioms calculated
end AppendixE.Lane.Trial
