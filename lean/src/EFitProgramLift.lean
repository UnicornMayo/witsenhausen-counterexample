import EFitProgramMeta

/-! Computing the nominal reference on a univariate chart and
substituting that chart into either bivariate incidence. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set
set_option maxHeartbeats 3900000
set_option maxRecDepth 9700

def Input.get (a : Input) : Component → Expr
  | .a => a.a
  | .alpha => a.α
  | .beta => a.β
  | .dalpha => a.da
  | .dbeta => a.db
  | .charge => a.c
  | .rate => a.dc

def Input.build (f : Component → Expr) : Input :=
  ⟨f .a,f .alpha,f .beta,f .dalpha,f .dbeta,f .charge,f .rate⟩

def reference (z : Expr) : Field → Expr
  | .h => (raw z).h
  | .k => (raw z).k
  | .u => (raw z).u
  | .out i => (raw z).out.get i
  | .back i => (raw z).back.get i
  | .potential => refPlus z

def lifted (z : Expr) : Meta :=
  ⟨lift .h z,lift .k z,lift .u z,Input.build fun i => lift (.out i) z,
    Input.build fun i => lift (.back i) z⟩

def oriented (z : Expr) (f : Bool) :=
  if f then (lifted (-z)).flip else lifted z

def pot (z : Expr) (f : Bool) :=
  if f then (oriented z true).cost (full z)-lift .potential (-z)*ratio (z-radius (-z)) z
  else lift .potential z*ratio (z+radius z) z

variable (x y : ℝ) (a : Input) (z : Expr) (f : Bool)
@[simp] theorem Input.get_real (i : Component) :
    eval x y (a.get i)=i.get (a.real x y) := by cases i <;> rfl
@[simp] theorem reference_real (i : Field) :
    eval x y (reference z i)=i.get (eval x y z) := by
  cases i <;> simp [reference,Field.get]
@[simp] theorem lifted_real : (lifted z).real x y=Compare.raw (eval x y z) := rfl
@[simp] theorem oriented_real :
    (oriented z f).real x y=Compare.oriented (eval x y z) f := by
  cases f <;> simp [oriented,Compare.oriented]
@[simp] theorem pot_real : eval x y (pot z f)=Compare.pot (eval x y z) f := by
  cases f <;> simp [pot,Compare.pot,Field.get,End.Ref.left,End.Ref.right]

end AppendixE.Fit.Code

namespace AppendixE.Fit.Loop
open Real Set Ball Code
set_option maxHeartbeats 3150000
set_option maxRecDepth 9200

variable {α : Type*} {C : Relation α} {a b t : α} {z m k r : ℝ}
  {p s : ℕ → α} {n : ℕ} {f : Field} {c : ℕ → ℝ}

structure Modes (C : Relation α) (a : α) (p : ℕ → α) (n : ℕ) : Prop where
  init : C (p 0) 1
  first : ∀ x, C a x → C (p 1) x
  step : ∀ i, i+2 ≤ n → ∀ x, C a x → ∀ y, C (p (i+1)) y → ∀ z, C (p i) z →
    C (p (i+2)) (2*x*y-z)

theorem Modes.eval (h : Modes C a p n) (hx : C a z) (i : ℕ) (hi : i ≤ n) :
    C (p i) (mode z i) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [mode];exact h.init
  | one => rw [mode];exact h.first _ hx
  | more i ih₀ ih₁ =>
    rw [mode]
    exact h.step i hi z hx _ (ih₁ (by omega)) _ (ih₀ (by omega))

theorem Modes.substitute (h : Modes C a p n)
    (hk : 0 < k) (hz : |z-m| ≤ k)
    (hr : ∀ u ∈ unit, Close (f.get (m+k*u)) (∑ i ∈ Finset.range (n+1), c i*Cheb.T i u) r)
    (ha : C a ((z-m)/k)) (hs : Fold C p s n fun i v => c i*v)
    (hw : Widen C (s (n+1)) t r) :
    C t (f.get z) :=
  hw _ (hs.eval (h.eval ha)) _ (Ball.lift hk hz hr)

theorem univariate {β : Type*} {M : Machine β} {C : ℝ → Relation β}
    {arg : Expr} (ha : ∀ u ∈ unit, Code.eval u 0 arg=m+k*u)
    (hm : ∀ u ∈ unit, M.Sound (C u) u 0)
    (hp : ∀ u ∈ unit, ∀ x, C u (M.run (reference arg f)) x →
      Close x (∑ i ∈ Finset.range (n+1), c i*Cheb.T i u) r) :
    ∀ u ∈ unit, Close (f.get (m+k*u)) (∑ i ∈ Finset.range (n+1), c i*Cheb.T i u) r := by
  intro u hu
  have hh := (hm u hu).run (reference arg f)
  rw [reference_real,ha u hu] at hh
  exact hp u hu _ hh

#print axioms univariate
#print axioms Modes.substitute
end AppendixE.Fit.Loop
