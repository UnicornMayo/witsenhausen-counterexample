import EFitProgramInputs
import EFitProgramVec

/-! The common prediction, the incidence correction and its
log-odds derivative use exactly the same oriented coefficients. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set
set_option maxHeartbeats 3900000
set_option maxRecDepth 9700

namespace Meta
variable (m : Meta)
def p₀ := vec m.u m.out.a 0.82 (-1.64*m.u) m.out.β 1 0
def m₀ := vec m.u m.back.a 0.82 (-1.64*m.u) (-m.back.β) 1 0
def base := (m.p₀.plus m.m₀ 1).quadratic (1.04+m.out.α+m.back.α)
def δ (a : Input) (η : Expr) :=
  (vec m.u a.a η (a.α-m.out.α-2*η*m.u) a.β 0.625 a.c).plus m.p₀ (-1)
def derivVec (a : Input) (η : Expr) :=
  slope m.u (a.α-m.out.α-2*η*m.u) a.β a.da a.db a.dc
def point (x : Expr) := m.k * (x-m.h)
def cost (M : Moments) := m.base.dot (shift M m.h m.k)+0.04*M 2-0.16691*M 0

variable (x y : ℝ) (a : Input) (η : Expr) (M : Moments)
@[simp] theorem h_real : eval x y m.h=(m.real x y).h := rfl
@[simp] theorem k_real : eval x y m.k=(m.real x y).k := rfl
@[simp] theorem u_real : eval x y m.u=(m.real x y).u := rfl
@[simp] theorem out_real : m.out.real x y=(m.real x y).out := rfl
@[simp] theorem back_real : m.back.real x y=(m.real x y).back := rfl
@[simp] theorem p₀_real : m.p₀.real x y=(m.real x y).p₀ := by simp [p₀,Compare.Meta.p₀]
@[simp] theorem m₀_real : m.m₀.real x y=(m.real x y).m₀ := by simp [m₀,Compare.Meta.m₀]
@[simp] theorem base_real : m.base.real x y=(m.real x y).base := by simp [base,Compare.Meta.base]
@[simp] theorem δ_real : (m.δ a η).real x y=(m.real x y).δ (a.real x y) (eval x y η) := by
  simp [δ,Compare.Meta.δ]
@[simp] theorem derivVec_real :
    (m.derivVec a η).real x y=(m.real x y).derivVec (a.real x y) (eval x y η) := by
  simp [derivVec,Compare.Meta.derivVec]
@[simp] theorem point_real : eval x y (m.point η)=(m.real x y).point (eval x y η) := rfl
@[simp] theorem cost_real : eval x y (m.cost M)=(m.real x y).cost (momentsVal x y M) := by
  simp [cost,Compare.Meta.cost]
  rfl
end Meta

def last (z : Expr) :=
  let m := full z
  let a := inward z
  let h := m 1/m 0
  let lam := 0.0016/(1.04+a.α)
  (a.a-0.16691)*m 0+0.04*m 2-lam*(m 2-m 1*h)

def refPlus (z : Expr) :=
  let y := succ z
  let x := succ y
  let v := succ x;
  -((raw y).cost (full y)*ratio y (z+radius z)) -
    (raw x).cost (full x)*ratio x (z+radius z) - (last v)*ratio v (z+radius z)

@[simp] theorem last_real (x y : ℝ) (z : Expr) :
    eval x y (last z)=Compare.last (eval x y z) := by simp [last,Compare.last]
@[simp] theorem refPlus_real (x y : ℝ) (z : Expr) :
    eval x y (refPlus z)=Compare.refPlus (eval x y z) := by
  simp [refPlus,Compare.refPlus,End.Ref.right]

#print axioms refPlus_real
end AppendixE.Fit.Code
