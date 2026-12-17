import EFitProgramOps

/-! Fourth-degree polynomials and shifted Gaussian moment vectors. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set
set_option maxHeartbeats 3900000
set_option maxRecDepth 9050

abbrev Moments := ℕ → Expr
def momentsVal (x y : ℝ) (M : Moments) := fun i => eval x y (M i)
def shift (m : Moments) (h k : Expr) (i : ℕ) :=
  sum (fun j => nat (i.choose j)*m j*(-h)^(i-j)) (i+1)*k^i

structure Vec where
  c₀ : Expr
  c₁ : Expr
  c₂ : Expr
  c₃ : Expr
  c₄ : Expr

def Vec.real (x y : ℝ) (a : Vec) : Compare.Vec :=
  ⟨eval x y a.c₀,eval x y a.c₁,eval x y a.c₂,eval x y a.c₃,eval x y a.c₄⟩
def Vec.plus (a b : Vec) (s : Expr) : Vec :=
  ⟨a.c₀+s*b.c₀,a.c₁+s*b.c₁,a.c₂+s*b.c₂,a.c₃+s*b.c₃,a.c₄+s*b.c₄⟩
def Vec.quadratic (a : Vec) (d : Expr) : Vec := {a with c₂ := a.c₂-d}
def Vec.atPoint (a : Vec) (t : Expr) := (((a.c₄*t+a.c₃)*t+a.c₂)*t+a.c₁)*t+a.c₀
def Vec.dot (a : Vec) (m : Moments) := a.c₀*m 0+a.c₁*m 1+a.c₂*m 2+a.c₃*m 3+a.c₄*m 4

def conv (a b c d e f : Expr) : Vec := ⟨a*d,a*e+b*d,a*f+b*e+c*d,b*f+c*e,c*f⟩
def vec (u a η χ β q g : Expr) : Vec :=
  Vec.plus ⟨a+η*u^2,-3*β*u,χ,β,-2*g⟩
    (conv (-3*β*u) (2*χ) (3*β) (-3*β*u) (2*χ) (3*β)) (-q)
def slope (u χ β χ' β' g' : Expr) : Vec :=
  Vec.plus ⟨0,-3*β'*u,χ',β',-2*g'⟩
    (conv (-3*β*u) (2*χ) (3*β) (-3*β'*u) (2*χ') (3*β')) (-1.25)

variable (x y : ℝ) (a b : Vec) (M : Moments) (u v h k β χ η q g : Expr)
@[simp] theorem full_real : momentsVal x y (full h)=Compare.full (eval x y h) :=
  funext (full_eval x y h)
@[simp] theorem shift_real :
    momentsVal x y (shift M h k)=Series.shift (momentsVal x y M) (eval x y h) (eval x y k) := by
  funext i
  simp [momentsVal,shift,Series.shift]

@[simp] theorem plus_real : (a.plus b u).real x y=(a.real x y).plus (b.real x y) (eval x y u) := rfl
@[simp] theorem quad_real : (a.quadratic u).real x y=(a.real x y).quadratic (eval x y u) := rfl
@[simp] theorem dot_real : eval x y (a.dot M)=(a.real x y).dot (momentsVal x y M) := rfl
@[simp] theorem at_real : eval x y (a.atPoint u)=(a.real x y).val (eval x y u) := by
  simp [Vec.atPoint,Vec.real,Compare.Vec.val];ring
@[simp] theorem vec_real : (vec u v η χ β q g).real x y=Compare.vec
    (eval x y u) (eval x y v) (eval x y η) (eval x y χ)
    (eval x y β) (eval x y q) (eval x y g) := rfl
@[simp] theorem slope_real : (slope u χ β h k g).real x y=Compare.slope
    (eval x y u) (eval x y χ) (eval x y β) (eval x y h)
    (eval x y k) (eval x y g) := by
  simp [Vec.real,slope,Compare.slope,Vec.plus,Compare.Vec.plus,conv,Compare.conv]

#print axioms shift_real
#print axioms at_real
end AppendixE.Fit.Code
