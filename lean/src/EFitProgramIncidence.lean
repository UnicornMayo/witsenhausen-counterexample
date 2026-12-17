import EFitProgramLift

/-! The two incidences have their outside switch at the nominal
coordinate p=−R(−z). Both integrals over the matching end strip
therefore vanish. The inner switch is represented as offset q. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set End.Ref
set_option maxHeartbeats 4100000
set_option maxRecDepth 9950

def mass (z q : Expr) (i : ℕ) := mom z z q i-mom z z (-radius (-z)) i
def strip (z q : Expr) (i : ℕ) := mom z (z+radius z) (q-radius z) i

structure Charge where
  price : Expr
  gp : Expr
  gq : Expr
  flow : Expr

def Charge.real (x y : ℝ) (a : Charge) : Compare.Charge :=
  ⟨eval x y a.price,eval x y a.gp,eval x y a.gq,eval x y a.flow⟩

def correction (z q : Expr) (j : Meta) (a : Input) (η : Expr) :=
  let w := shift (mass z q) j.h j.k
  let t := strip z q
  j.cost t-0.085*(t 1-radius z*t 0)+(j.δ a η).dot w

def incidence (z q : Expr) (a : Input) (η : Expr) (f : Bool) : Charge :=
  let j := oriented z f
  let δ := j.δ a η
  let w := shift (mass z q) j.h j.k
  ⟨pot z f+correction z q j a η,
   -δ.atPoint (j.point (-radius (-z))),
   0.04*q^2-0.16691-0.085*(q-radius z)+(j.base.plus δ 1).atPoint (j.point q),
   (j.derivVec a η).dot w⟩

theorem actual (z q : ℝ) (i : ℕ) :
    Compare.window z (left z) (z+q) i =
      Series.moments z z q i-Series.moments z z (-R (-z)) i := by
  rw [left,sub_eq_add_neg,Compare.state_eq]

theorem outwardStrip (z q : ℝ) (i : ℕ) :
    Compare.window z (right z) (z+q) i=Series.moments z (z+R z) (q-R z) i := by
  rw [Compare.window,right,add_sub_add_left_eq_sub]

theorem empty (z p : ℝ) (i : ℕ) : Compare.window z p p i=0 := by
  rw [Compare.window_eq,intervalIntegral.integral_same,zero_div]

theorem first (z : ℝ) : left z-z= -R (-z) := by rw [left];ring

variable (x y : ℝ) (z q η : Expr) (a : Input) (j : Meta) (f : Bool)

@[simp] theorem mass_eval (i : ℕ) :
    eval x y (mass z q i)=Compare.window (eval x y z) (left (eval x y z))
      (eval x y z+eval x y q) i := by
  simp [mass,actual]
@[simp] theorem mass_real :
    momentsVal x y (mass z q)=Compare.window (eval x y z) (left (eval x y z))
      (eval x y z+eval x y q) := funext (mass_eval x y z q)

@[simp] theorem strip_eval (i : ℕ) :
    eval x y (strip z q i)=Compare.window (eval x y z) (right (eval x y z))
      (eval x y z+eval x y q) i := by
  simp [strip,outwardStrip]
@[simp] theorem strip_real :
    momentsVal x y (strip z q)=Compare.window (eval x y z) (right (eval x y z))
      (eval x y z+eval x y q) := funext (strip_eval x y z q)

@[simp] theorem correction_real :
    eval x y (correction z q j a η) =
      Compare.correction (eval x y z) (left (eval x y z)) (eval x y z+eval x y q)
        (j.real x y) (a.real x y) (eval x y η) := by
  simp [correction,Compare.correction,empty]

@[simp] theorem incidence_real :
    (incidence z q a η f).real x y =
      Compare.incidence (eval x y z) (left (eval x y z)) (eval x y z+eval x y q)
        (a.real x y) (eval x y η) f := by
  simp [incidence,Compare.incidence,Charge.real,first]

#print axioms incidence_real
end AppendixE.Fit.Code
