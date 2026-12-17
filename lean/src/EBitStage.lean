import EFitLaneBook

/-! Congruence equations for the packed interpreter. The output of
each step is checked against the actual operation by kernel conversion.
No assertion about the correctness of a proposed value is imported. -/
noncomputable section
namespace AppendixE.Lane.Stage
open Fit.Code
set_option maxHeartbeats 3100000

def moment (F : Format) (g : Guides) (j : ℕ) (z w : Expr)
    (a b c : Node) : Node :=
  if z=w then node (F.core a.ball c.ball j)
  else F.momentNode g j a b c

variable (F : Format) (g : Guides) (s : Special)

theorem leaf (l : Leaf) (u : Node) (h : F.start l = u) :
    F.quick g s (.leaf l) = u := by rw [Format.quick,h]

theorem unary (f : Single) (a : Expr) (v u : Node)
    (h : F.quick g s a = v) (k : F.unary g s f v = u) :
    F.quick g s (.single f a) = u := by rw [Format.quick,h,k]

theorem pair (f : PairOp) (a b : Expr) (v w u : Node)
    (h : F.quick g s a = v) (j : F.quick g s b = w)
    (k : F.fastBinary g s f a v w = u) :
    F.quick g s (.pair f a b) = u := by rw [Format.quick,h,j,k]

theorem mom (i : ℕ) (z w d : Expr) (a b c u : Node)
    (h : F.quick g s z = a) (j : F.quick g s w = b)
    (l : F.quick g s d = c) (k : moment F g i z w a b c = u) :
    F.quick g s (.mom i z w d) = u := by rw [Format.quick,h,j,l];exact k

theorem page (p : Page) (f : Face) (a b c : Node)
    (h : p.chart.quick p.guides p.special (values f).g₀ = a)
    (k : p.chart.quick p.guides p.special (values f).g₁ = b)
    (l : p.chart.quick p.guides p.special (price f) = c)
    (r : Report.check ⟨a.ball,b.ball,c.ball⟩ p.chart f = true) :
    p.quick f = true := by
  unfold Page.quick Format.quickReport Format.fast
  rw [h,k,l]
  exact r

def refExpr (B : Book) (i : ℕ) := reference ((B.line 0).arg B.f) (B.field i)

theorem line (B : Book) (i : ℕ) (a : Node)
    (h : B.f.quick B.g (Special.direct B.f B.pick) (refExpr B i) = a)
    (r : (decide (B.f.k = 92 ∧ 0<(B.line i).width ∧ (B.line i).width=(B.line 0).width ∧
       (B.line i).center=(B.line 0).center) &&
       B.f.near a.ball [(B.line i).p] (B.line i).error) = true) : B.fastVerify i = true := by
  unfold Book.fastVerify Format.fast
  unfold refExpr at h
  dsimp only
  rw [h]
  exact r

/-- A convenient encoding for the elaborator. The correctness proof
for a stage checks the actual Node, not this encoding. -/
def compact (v : Node) : ℕ :=
  match v.ball with
  | none => 0
  | some a =>
    let t := match v.tag with | some k => k+1 | none => 0
    (a.u.natAbs * 2 + if a.u<0 then 1 else 0)*2^1024 + a.r.toNat*2^512 + t + 1

#print axioms page
#print axioms line
end AppendixE.Lane.Stage
