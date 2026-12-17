import EFitChart
import EFitLoop

/-! Scalar instruction language for the chart. The interpretation
uses the actual moments, heat integrals and reference data. Each
model operation can be verified by its own local checker. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set
set_option maxHeartbeats 2900000
set_option maxRecDepth 8600

inductive Component where
  | a | alpha | beta | dalpha | dbeta | charge | rate
  deriving DecidableEq
inductive Field where
  | h | k | u | out (c : Component) | back (c : Component) | potential
  deriving DecidableEq

def Component.get (c : Component) (a : Heat.Input) : ℝ :=
  match c with
  | .a => a.a
  | .alpha => a.α
  | .beta => a.β
  | .dalpha => a.α'
  | .dbeta => a.β'
  | .charge => a.c
  | .rate => a.c'

def Field.get (c : Field) (x : ℝ) : ℝ :=
  match c with
  | .h => (Compare.raw x).h
  | .k => (Compare.raw x).k
  | .u => (Compare.raw x).u
  | .out tag => tag.get (Compare.raw x).out
  | .back tag => tag.get (Compare.raw x).back
  | .potential => Compare.refPlus x

inductive Leaf where
  | X | Y | slope (f : Face) | nat (n : ℕ) | sci (n : ℕ) (s : Bool) (k : ℕ)
  deriving DecidableEq
inductive Single where
  | neg | root | exp | log | pow (n : ℕ) | lift (i : Field)
  deriving DecidableEq
inductive PairOp where
  | add | sub | mul | div | heat (i : ℕ)
  deriving DecidableEq

inductive Expr where
  | leaf (c : Leaf)
  | single (f : Single) (x : Expr)
  | pair (f : PairOp) (x y : Expr)
  | mom (i : ℕ) (z w d : Expr)

instance (n : ℕ) : OfNat Expr n := ⟨.leaf (.nat n)⟩
instance : OfScientific Expr := ⟨fun n s k => .leaf (.sci n s k)⟩
instance : Add Expr := ⟨.pair .add⟩
instance : Sub Expr := ⟨.pair .sub⟩
instance : Mul Expr := ⟨.pair .mul⟩
instance : Div Expr := ⟨.pair .div⟩
instance : Neg Expr := ⟨.single .neg⟩
instance : Pow Expr ℕ := ⟨fun x i => .single (.pow i) x⟩

def Leaf.val (x y : ℝ) : Leaf → ℝ
  | .X => x
  | .Y => y
  | .slope f => Compare.slopeValue f x y
  | .nat n => n
  | .sci n s k => OfScientific.ofScientific n s k

def Single.val : Single → ℝ → ℝ
  | .neg => (-·)
  | .root => Real.sqrt
  | .exp => Real.exp
  | .log => Real.log
  | .pow n => (· ^ n)
  | .lift i => i.get

def PairOp.val : PairOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .heat i => fun d L => Series.heat d L i

def eval (x y : ℝ) : Expr → ℝ
  | .leaf c => c.val x y
  | .single f a => f.val (eval x y a)
  | .pair f a b => f.val (eval x y a) (eval x y b)
  | .mom i z w d => Series.moments (eval x y z) (eval x y w) (eval x y d) i

variable {α : Type*}
structure Machine (α : Type*) where
  leaf : Leaf → α
  single : Single → α → α
  pair : PairOp → α → α → α
  mom : ℕ → α → α → α → α

def Machine.run (m : Machine α) : Expr → α
  | .leaf c => m.leaf c
  | .single f a => m.single f (m.run a)
  | .pair f a b => m.pair f (m.run a) (m.run b)
  | .mom i z w d => m.mom i (m.run z) (m.run w) (m.run d)

structure Machine.Sound (m : Machine α) (C : Loop.Relation α) (x y : ℝ) : Prop where
  atom : ∀ c, C (m.leaf c) (c.val x y)
  unary : ∀ f a, Loop.Unary C a (m.single f a) f.val
  binary : ∀ f a b, Loop.Binary C a b (m.pair f a b) f.val
  moment : ∀ i a b c z w d, C a z → C b w → C c d →
    C (m.mom i a b c) (Series.moments z w d i)

theorem Machine.Sound.run {m : Machine α} {C : Loop.Relation α} {x y : ℝ}
    (h : m.Sound C x y) (e : Expr) : C (m.run e) (eval x y e) := by
  induction e with
  | leaf c => exact h.atom c
  | single f a ih => exact h.unary f _ _ ih
  | pair f a b i j => exact h.binary f _ _ _ i _ j
  | mom i z w d i₁ i₂ i₃ => exact h.moment _ _ _ _ _ _ _ i₁ i₂ i₃

#print axioms Machine.Sound.run
end AppendixE.Fit.Code
