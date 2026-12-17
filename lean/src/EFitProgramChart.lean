import EFitProgramPair
import EPhysicalPrice

/-! Chart assembly. No approximate optimality or consistency of the
witness update is required. Each of the three faces exposes three
scalar expressions to the checker. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set End.Ref
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

def debit (mid t g k : Expr) := ratio t mid*g^2/(2*(k-t*g/75))
def score (z d q : Expr) (f : Face) :=
  let v := evaluate z d q f
  let mid := z+d/2
  let p := z-radius (-z)
  v.cost+rate f*mom mid (z+q) (d-3.18-q) 0-
    debit mid p v.g₀ 0.015-ratio (z+d+2.16) mid*v.g₂^2/0.03-
    debit mid (z+q) v.g₁ 0.04

def source : Face → Expr
  | .inner => -3.75/2+3.75*X/2
  | _ => 17/2+17*X/2
def distance (f : Face) :=
  let z := source f
  let low := if f=.inner then 5.8 else 5.8+0.6*z*(z-10)/119
  let rad := (8.26-low)/2
  (8.26-rad)+rad*Y
def offset (f : Face) :=
  let z := source f
  let d := distance f
  let gap := d-radius z-radius (-(z+d))
  radius z+gap/2-2.25*(witness f-rate f)
def values (f : Face) := evaluate (source f) (distance f) (offset f) f
def price (f : Face) := score (source f) (distance f) (offset f) f

theorem finalWidth (z d q : ℝ) : z+d-3.18-(z+q) = d-3.18-q := by ring

variable (x y : ℝ) (z d q k : Expr) (f : Face)
@[simp] theorem debit_real : eval x y (debit z d q k)=
    Compare.debit (eval x y z) (eval x y d) (eval x y q) (eval x y k) := by
  simp [debit,Compare.debit]
@[simp] theorem score_real : eval x y (score z d q f)=
    Compare.score (mkedge (eval x y z) (eval x y d)) f
      (switches (eval x y z) (eval x y d) (eval x y q)) := by
  simp [score,Compare.score,mkedge,Edge.d,Edge.mid,switches,Compare.window,left,finalWidth]

@[simp] theorem source_real : eval x y (source f)=Compare.sourceMean f x := by
  cases f <;> simp [source,Compare.sourceMean,Face.lo,Face.hi]

@[simp] theorem distance_real :
    eval x y (distance f)=Compare.distance f (Compare.sourceMean f x) y := by
  unfold distance Compare.distance Compare.lower
  split <;> simp

theorem switches_real :
    switches (Compare.sourceMean f x) (Compare.distance f (Compare.sourceMean f x) y)
      (eval x y (offset f)) = Compare.triple f x y := by
  simp [offset,switches,Compare.triple,Compare.edge,Edge.d,left,right]

@[simp] theorem values_real :
    (values f).real x y=Compare.evaluate (Compare.edge f x y) f (Compare.triple f x y) := by
  rw [values,evaluate_eval,source_real,distance_real,switches_real]
  rfl

@[simp] theorem price_real :
    eval x y (price f)=Compare.score (Compare.edge f x y) f (Compare.triple f x y) := by
  rw [price,score_real,source_real,distance_real,switches_real]
  rfl

#print axioms values_real
#print axioms price_real
end AppendixE.Fit.Code
