import EBitGeometry
import EFitLaneInput

/-! The five means in one scalar reference call and both radii at
each mean. The finite test guarantees that none of the model
operations failed and bounds the errors of all fifteen outputs. -/
noncomputable section
namespace AppendixE.Lane.Geometry
open Sign End.Ref
open Fit.Ball (unit)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

inductive Point where | back | base | first | second | third
inductive Field where | mean | plus | minus

structure Proposal where
  radii : Point → Grid × Grid
  back : Grid
  first : Grid
  second : Grid
  third : Grid

def center (z : ℝ) : Point → ℝ
  | .back => -N (-z)
  | .base => z
  | .first => N z
  | .second => N (N z)
  | .third => N (N (N z))

def value (z : ℝ) (i : Point) : Field → ℝ
  | .mean => center z i
  | .plus => R (center z i)
  | .minus => R (-center z i)

def step (F : Format) (a : Model) (p : Proposal) : Point → Model
  | .back => (F.next (a.map Ball.neg) (F.radius (a.map Ball.neg) (p.radii .base).2)
      p.back).map Ball.neg
  | .base => a
  | .first => F.next a (F.radius a (p.radii .base).1) p.first
  | .second =>
    let b := F.next a (F.radius a (p.radii .base).1) p.first
    F.next b (F.radius b (p.radii .first).1) p.second
  | .third =>
    let b := F.next a (F.radius a (p.radii .base).1) p.first
    let c := F.next b (F.radius b (p.radii .first).1) p.second
    F.next c (F.radius c (p.radii .second).1) p.third

def model (F : Format) (a : Model) (p : Proposal) (i : Point) : Field → Model
  | .mean => step F a p i
  | .plus => F.radius (step F a p i) (p.radii i).1
  | .minus => F.radius ((step F a p i).map Ball.neg) (p.radii i).2

def checkPoint (e : ℤ) (m : Field → Model) :=
  Model.tight (m .mean) e && Model.tight (m .plus) e && Model.tight (m .minus) e

def check (e : ℤ) (m : Point → Field → Model) :=
  checkPoint e (m .back) && checkPoint e (m .base) && checkPoint e (m .first) &&
  checkPoint e (m .second) && checkPoint e (m .third)

def Certified (F : Format) (x y : ℝ) (a : Model) (s : ℝ) (e : ℤ) :=
  ∃ p : Ball, a=some p ∧ p.r ≤ e ∧ F.Holds x y p s

variable {F : Format} {a : Model} {x y z : ℝ} {e : ℤ}

theorem valid_step (ha : F.Valid x y a z) (p : Proposal) (i : Point) :
    F.Valid x y (step F a p i) (center z i) := by
  have hb := ha.next (ha.radius (p.radii .base).1) p.first
  have hc := hb.next (hb.radius (p.radii .first).1) p.second
  cases i with
  | back => exact (ha.neg.next (ha.neg.radius (p.radii .base).2) p.back).neg
  | base => exact ha
  | first => exact hb
  | second => exact hc
  | third => exact hc.next (hc.radius (p.radii .second).1) p.third

theorem valid_model (ha : F.Valid x y a z) (p : Proposal) (i : Point) (j : Field) :
    F.Valid x y (model F a p i j) (value z i j) := by
  have h := valid_step ha p i
  cases j with
  | mean => exact h
  | plus => exact h.radius (p.radii i).1
  | minus => exact h.neg.radius (p.radii i).2

theorem checked {m : Point → Field → Model} (h : check e m = true) (i : Point) (j : Field) :
    Model.tight (m i j) e = true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  have hh : checkPoint e (m i) = true := by
    cases i with
    | back => exact h.1.1.1.1
    | base => exact h.1.1.1.2
    | first => exact h.1.1.2
    | second => exact h.1.2
    | third => exact h.2
  unfold checkPoint at hh
  simp only [Bool.and_eq_true] at hh
  cases j with
  | mean => exact hh.1.1
  | plus => exact hh.1.2
  | minus => exact hh.2

theorem sound (ha : F.Valid x y a z) {p : Proposal} (h : check e (model F a p) = true)
    (i : Point) (j : Field) :
    Certified F x y (model F a p i j) (value z i j) e :=
  (valid_model ha p i j).tight (checked h i j)

def scalar : Format := ⟨240,32,0,92⟩
def line (a b d : ℤ) := scalar.gridIn [[a,b]] d

theorem line_valid (hx : x ∈ unit) {d : ℤ} (hd : 0 < d) (a b : ℤ) (y : ℝ) :
    scalar.Valid x y (line a b d) (((a:ℝ)+b*x)/d) := by
  simpa [line,surface,series,Cheb.one hx] using
    Format.Valid.gridIn (F:=scalar) (x:=x) (y:=y) [[a,b]] hd

#print axioms sound
#print axioms line_valid
end AppendixE.Lane.Geometry
